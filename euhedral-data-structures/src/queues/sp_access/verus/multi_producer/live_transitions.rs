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
    LiveVacancy, LiveWitness, MpLinkOut, MpLinkPayload, MpLinkRest, ResizePhase, ResizePhaseTok,
    StagedNext, active_gen_valid, all_gen_fixed_map, consumer_valid, cycle_valid,
    epoch_authorizes_next_claim, epoch_reuse_valid, gen_end, gen_entry_valid,
    gen_entry_valid_fields, gen_fixed_map, gen_frozen, gen_intervals_valid, head_carries_vacated,
    initial_epoch_limit, live_inv, logs_valid, mp_entry_right_monotonic, mp_entry_right_valid,
    observer_valid, phase_valid, pub_valid, tail_views_monotone, tail_views_monotone_at,
    tail_views_valid, witness_id, words_valid,
};
use super::observations::{self, GenLog, StartBound, TailRead};
use super::{MpEpochHistory, MpTailHistory, ResizeClaim, TailReservation, tail_reservation};
use crate::queues::chunk::front_selection::Marker;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::returned::Payload;
use crate::queues::chunk::successor::verus::{LinkPublication, StagedLink};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::queue_utils::{INCREMENT, RESIZING};
use crate::queues::sp_access::verus::{
    HeadRight, TicketEvidence, TicketObservation, ticket_observation,
};
use crate::queues::verus::chunk_access::SuccessorWrite;
use crate::queues::verus::chunk_window::SideRight;
use crate::queues::verus::growing_physical::life::{Hold, Life, PosState, Reader, RetiredLife};
use crate::queues::verus::growing_physical::loan::{self, Released};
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
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;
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
        prior_state.tail.hist().value(prior_state.tails@.tip()) & RESIZING == 0,
        generation == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
    ensures
        prior_state.generations.contains_key(generation),
        ({
            let eg = GenEntry::from_parts(prior_state.generations[generation]);
            let meta = eg.fixed@;
            &&& eg.life.is_some()
            &&& 0 < meta.key.slots() <= usize::MAX
            &&& meta.key.slots() == key.slots
            &&& meta.key.slots() == meta.owner.1@.chunk_value().slot_values().len()
            &&& Life::from_parts(eg.life.unwrap()).key == guarded_key(meta.key, meta.owner, meta.share_id)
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
            let eg = GenEntry::from_parts(prior_state.generations[generation]);
            let active = Life::from_parts(eg.life.unwrap());
            &&& eg.life.is_some()
            &&& old(life).valid()
            &&& old(life).key == active.key
            &&& old(life).instance == active.instance
            &&& old(life).consumed == active.consumed
            &&& old(life).vacated == active.vacated
            &&& old(life).points == active.points
            &&& old(life).loaned_word == active.loaned_word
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
        final(life).loaned_word == old(life).loaned_word,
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
        state.staged_next == prior_state.staged_next,
        state.staged_next.is_none(),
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
            &&& eg_before.life.is_some()
            &&& eg_after.life.is_some()
            &&& old_life == Life::from_parts(eg_before.life.unwrap())
            &&& life == Life::from_parts(eg_after.life.unwrap())
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_after.instance == eg_before.instance
            &&& eg_after.retired == eg_before.retired
            &&& eg_after.link_point == eg_before.link_point
            &&& eg_after.link_word == eg_before.link_word
            &&& eg_after.successor == eg_before.successor
            &&& eg_after.consumer_start == eg_before.consumer_start
            &&& eg_after.link_handoff == eg_before.link_handoff
        }),
        life.valid(),
        life.loaned_word == old_life.loaned_word,
        life.key == old_life.key,
        life.instance == old_life.instance,
        life.consumed == old_life.consumed,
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
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(
        prior_tails.valid(prior_tail)
        && prior_state.epochs@.valid(prior_state.epoch)
        && super::coherence::coherent(
            prior_tails, prior_tail, prior_state.epochs@, prior_state.epoch, key.words.window() as int,
        )
        && (forall |gx: nat| #[trigger] prior_state.generations.contains_key(gx) ==> gen_entry_valid(key, prior_state, gx))
    ) by {
        reveal(live_inv);
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg_after = GenEntry::from_parts(state.generations[gx]);
        let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
        let f = eg_after.fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        assert(state.tail.hist().value(f.born_tail_stamp) == prior_tail.hist().value(f.born_tail_stamp));
        assert(state.tail.hist().thread_view(f.born_tail_stamp) == prior_tail.hist().thread_view(f.born_tail_stamp));
        if eg_after.life.is_some() {
            let l_after = Life::from_parts(eg_after.life.unwrap());
            let l_before = Life::from_parts(eg_before.life.unwrap());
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
        }
        if eg_after.link_handoff.is_some() {
            let lh = FrozenLinkHandoff::from_parts(eg_after.link_handoff.unwrap());
            assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
            assert(lh.freeze_stamp != write_stamp);
            assert(prior_tail.hist().contains_timestamp((lh.freeze_stamp - 1) as nat));
            assert((lh.freeze_stamp - 1) as nat != write_stamp);
            assert(prior_state.generations.contains_key(lh.next_gen));
            assert(state.generations.contains_key(lh.next_gen));
            let next_before = GenEntry::from_parts(prior_state.generations[lh.next_gen]);
            let next_after = GenEntry::from_parts(state.generations[lh.next_gen]);
            assert(next_after.fixed == next_before.fixed);
            assert(next_after.consumer_start == next_before.consumer_start);
            let next_f = next_before.fixed@;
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
    assert(prior_eg.life.is_some()
        && prior_eg.retired.is_none()
        && prior_eg.link_handoff.is_none()
        && prior_eg.instance == prior_meta.instance
        && Life::from_parts(prior_eg.life.unwrap()).instance == prior_meta.instance
        && Life::from_parts(prior_eg.life.unwrap()).key == guarded_key(prior_meta.key, prior_meta.owner, prior_meta.share_id)
        && Life::from_parts(prior_eg.life.unwrap()).valid()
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
        assert(active_gen_valid(key, prior_state));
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
    let tracked GenEntry {
        fixed, instance: entry_inst, life: opt_life, retired: opt_retired,
        link_point, link_word, successor, consumer_start, link_handoff,
    } = GenEntry::unpack(entry_parts);
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(opt_life.tracked_unwrap(), entry_inst.clone());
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
        fixed, instance: entry_inst, life: Some(life.pack()), retired: opt_retired,
        link_point, link_word, successor, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(g, new_entry.pack());
    state.tails = Ghost(progress);
    state.ledger = Ghost(ledger);

    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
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
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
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
                let slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let l = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < l.end
                        &&& (l.frozen matches Some(fr) ==> p < fr)
                        &&& l.marks.contains_key(p)
                        &&& l.marks[p].id() == mid
                        &&& pv.contains(l.marks[p]@.granted)
                        &&& !(l.state(p) is Claimed)
                        &&& (l.records.contains_key(p) ==> S::item(l.records[p].0) == it)
                        &&& (p == l.consumed ==> (l.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (l.state(p) is Loaned ==> (l.messages[slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (l.state(p) is Published ==> {
                            let full = l.with_link_word(eg.link_point@);
                            &&& full.messages[slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == l.consumed && l.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == l.consumed
                                    && (full.all_points()[slot].get_timestamp(l.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(old_life.marks.contains_key(p));
                assert(life.marks[p] == old_life.marks[p]);
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            assert(prior_state.generations.contains_key(gx));
            if gx == g {
                assert forall |p: int| #[trigger] life.marks.contains_key(p)
                    && !(life.state(p) is Claimed)
                    && Some(p) != life.frozen
                    implies state.pub_table@.contains_key(p) by {
                    if !old_life.marks.contains_key(p) {
                        assert(old_life.end <= p < end_pos / 2);
                        assert(life.state(p) is Claimed);
                        assert(false);
                    }
                    assert(life.marks[p] == old_life.marks[p]);
                    assert(prior_state.pub_table@.contains_key(p));
                };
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

/// Renewing the cached limit leaves each ticket covered by the tail
/// observation that already justified its reservation.
#[verifier::spinoff_prover]
proof fn renew_keeps_generations<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>,
    next: i64, event: UpdateData, new_pos: int,
)
    requires
        live_inv(key, prior_state),
        state == (LiveState { epoch: state.epoch, epochs: state.epochs, auth: state.auth, ..prior_state }),
        prior_state.epochs@.positions().contains_key(event.load_timestamp),
        store_insert_history(prior_state.epoch, state.epoch, next, event.load_timestamp + 1, event.store_message_view),
        state.epochs@.installed() == prior_state.epochs@.installed(),
        state.epochs@.positions() == prior_state.epochs@.positions().insert(event.load_timestamp + 1, new_pos),
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    let prior_epochs = prior_state.epochs@;
    let prior_epoch = prior_state.epoch;
    let epochs_after = state.epochs@;
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg = GenEntry::from_parts(state.generations[gx]);
        if eg.life.is_some() {
            let l = Life::from_parts(eg.life.unwrap());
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
        }
    };
}

/// The new epoch carries the exact head acquired by the renewing producer.
/// Older epochs keep their original head witnesses when the CAS inserts in a gap.
#[verifier::spinoff_prover]
proof fn renewal_preserves_head_credit<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior: LiveState<T, S>, state: LiveState<T, S>,
    before: ThreadView, event: UpdateData, next: i64, evidence: TicketEvidence,
)
    requires
        epoch_reuse_valid(key, prior),
        state.phase_auth@.epoch_reuse_floor == prior.phase_auth@.epoch_reuse_floor,
        state.head == prior.head,
        evidence.recorded(HeadRight::from_parts(state.head).word(), before),
        HeadRight::from_parts(state.head).positions().contains_key(evidence.observation().stamp),
        event.store_message_view.contains(before),
        store_insert_history(prior.epoch, state.epoch, next, event.load_timestamp + 1, event.store_message_view),
        state.epochs@.positions() == prior.epochs@.positions().insert(
            event.load_timestamp + 1,
            HeadRight::from_parts(state.head).positions()[evidence.observation().stamp] + key.words.window(),
        ),
        prior.epochs@.valid(prior.epoch),
    ensures epoch_reuse_valid(key, state),
{
    let head = HeadRight::from_parts(state.head);
    let write = event.load_timestamp + 1;
    let h = evidence.observation().stamp;
    prior.epochs@.positions_cover(prior.epoch);
    assert forall |e: nat| #[trigger] state.epochs@.positions().contains_key(e) implies {
        state.epochs@.positions()[e] <= initial_epoch_limit(key, state.phase_auth@.epoch_reuse_floor)
        || exists |j: nat| #[trigger] head.positions().contains_key(j)
            && state.epochs@.positions()[e] <= head.positions()[j] + key.words.window()
            && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(j))
            && seen_by(head.word(), state.epoch.hist().thread_view(e), j)
    } by {
        if e != write {
            assert(prior.epochs@.positions().contains_key(e));
            assert(state.epoch.hist().thread_view(e) == prior.epoch.hist().thread_view(e));
        } else {
            head.word().get_timestamp_monotonic(event.store_message_view, before);
            assert(seen_by(head.word(), event.store_message_view, h));
            assert(evidence.observation().message == head.word().hist().thread_view(h));
            ThreadView::contains_trans(before, evidence.observation().seen, evidence.observation().message);
            ThreadView::contains_trans(event.store_message_view, before, head.word().hist().thread_view(h));
            assert(state.epoch.hist().thread_view(e) == event.store_message_view);
        }
    };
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
    renew_keeps_generations(key, prior_state, *state, next, event, new_pos);
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations));
    ThreadView::contains_trans(after, event.intermediate_thread_view, before);
    ThreadView::contains_trans(event.store_message_view, after, before);
    renewal_preserves_head_credit(key, prior_state, *state, before, event, next, head_read.1@.0);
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
        state.staged_next == prior_state.staged_next,
        state.staged_next.is_none(),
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
            &&& eg_before.life.is_some()
            &&& eg_after.life.is_some()
            &&& old_life == Life::from_parts(eg_before.life.unwrap())
            &&& life == Life::from_parts(eg_after.life.unwrap())
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_after.instance == eg_before.instance
            &&& eg_after.retired == eg_before.retired
            &&& eg_after.link_point@ == Some(link_point)
            &&& eg_after.link_word == Some(link_point)
            &&& eg_after.successor is None
            &&& eg_after.consumer_start == eg_before.consumer_start
            &&& eg_after.link_handoff == eg_before.link_handoff
            &&& eg_after.link_handoff.is_none()
        }),
        life.valid_with_link(Some(link_point)),
        life.loaned_word == old_life.loaned_word,
        life.key == old_life.key,
        life.instance == old_life.instance,
        life.consumed == old_life.consumed,
        life.frozen == Some(l / 2),
        GenEntry::from_parts(state.generations[g_old]).fixed@.key.first < l / 2,
        forall |p: int| #[trigger] life.marks.contains_key(p) && p != l / 2 ==>
            old_life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(
        prior_tails.valid(prior_tail)
        && prior_state.epochs@.valid(prior_state.epoch)
        && super::coherence::coherent(
            prior_tails, prior_tail, prior_state.epochs@, prior_state.epoch, key.words.window() as int,
        )
        && (forall |gx: nat| #[trigger] prior_state.generations.contains_key(gx) ==> gen_entry_valid(key, prior_state, gx))
    ) by {
        reveal(live_inv);
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg_after = GenEntry::from_parts(state.generations[gx]);
        let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
        let f = eg_after.fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        assert(state.tail.hist().value(f.born_tail_stamp) == prior_tail.hist().value(f.born_tail_stamp));
        assert(state.tail.hist().thread_view(f.born_tail_stamp) == prior_tail.hist().thread_view(f.born_tail_stamp));
        if eg_after.life.is_some() {
            let l_after = Life::from_parts(eg_after.life.unwrap());
            let l_before = Life::from_parts(eg_before.life.unwrap());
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
        }
        if eg_after.link_handoff.is_some() {
            assert(gx != g_old);
            let lh = FrozenLinkHandoff::from_parts(eg_after.link_handoff.unwrap());
            assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
            assert(lh.freeze_stamp != write_stamp);
            assert(prior_tail.hist().contains_timestamp((lh.freeze_stamp - 1) as nat));
            assert((lh.freeze_stamp - 1) as nat != write_stamp);
            assert(prior_state.generations.contains_key(lh.next_gen));
            assert(state.generations.contains_key(lh.next_gen));
            let next_before = GenEntry::from_parts(prior_state.generations[lh.next_gen]);
            let next_after = GenEntry::from_parts(state.generations[lh.next_gen]);
            assert(next_after.fixed == next_before.fixed);
            assert(next_after.consumer_start == next_before.consumer_start);
            // Freezing adds the terminal mark strictly after the first grant.
            if lh.next_gen == g_old {
                let first = next_before.fixed@.key.first;
                assert(first < l / 2);
                assert(old_life.marks.contains_key(first));
                assert(life.marks.contains_key(first)) by {
                    let full = life.with_link_word(Some(link_point));
                    assert(full.valid());
                    assert(full.key.first == first);
                    assert(first < full.end);
                };
                assert(life.marks[first] == old_life.marks[first]);
            }
            let next_f = next_before.fixed@;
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
            &&& eg_before.life.is_some()
            &&& eg_after.life.is_some()
            &&& eg_before.retired.is_none()
            &&& eg_after.retired.is_none()
            &&& old_life == Life::from_parts(eg_before.life.unwrap())
            &&& life == Life::from_parts(eg_after.life.unwrap())
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_before.link_point@ is None
            &&& eg_after.link_point@ == Some(link_point)
            &&& eg_after.successor is None
        }),
        old_life.end == l / 2,
        life.end == l / 2 + 1,
        life.frozen == Some(l / 2),
        life.consumed == old_life.consumed,
        life.floor == old_life.floor,
        life.reader@ == old_life.reader@,
        life.records == old_life.records,
        forall |p: int| #[trigger] old_life.marks.contains_key(p) ==>
            life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
        forall |p: int| #[trigger] life.marks.contains_key(p) && p != l / 2 ==>
            old_life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
        life.with_link_word(Some(link_point)).all_points() =~= old_life.all_points(),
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
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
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
                let slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let lx = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr) ==> p < fr)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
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
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            assert(prior_state.generations.contains_key(gx));
            if gx == g_old {
                assert forall |p: int| #[trigger] life.marks.contains_key(p)
                    && !(life.state(p) is Claimed)
                    && Some(p) != life.frozen
                    implies state.pub_table@.contains_key(p) by {
                    assert(p != l / 2);
                    assert(old_life.marks.contains_key(p));
                    assert(life.marks[p] == old_life.marks[p]);
                    assert(prior_state.pub_table@.contains_key(p));
                };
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
        state.staged_next.is_none(),
        ({
            let eb = GenEntry::from_parts(prior_state.generations[g_old]);
            let ea = GenEntry::from_parts(state.generations[g_old]);
            &&& eb.life.is_some()
            &&& ea.life.is_some()
            &&& ea.retired.is_none()
            &&& ea.fixed@ == meta
            &&& ea.consumer_start == eb.consumer_start
            &&& ea.link_word == ea.link_point@
            &&& ea.link_handoff.is_none()
            &&& Life::from_parts(ea.life.unwrap()).consumed == Life::from_parts(eb.life.unwrap()).consumed
            &&& Life::from_parts(ea.life.unwrap()).vacated == Life::from_parts(eb.life.unwrap()).vacated
            &&& Life::from_parts(ea.life.unwrap()).loaned_word == Life::from_parts(eb.life.unwrap()).loaned_word
        }),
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
        state.phase_auth@.freeze_meta == Some(meta),
        state.phase_auth@.installed_epoch.is_none(),
        state.phase_auth@.staged_gen.is_none(),
        state.phase_auth@.staged_lease.is_none(),
        state.phase_auth@.staged_view.is_none(),
        state.phase_auth@.staged_meta.is_none(),
        state.phase_auth@.link_published.is_none(),
        state.phase_auth@.epoch_reuse_floor == 2 * meta.key.first,
    ensures
        meta.key.first < l / 2,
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
    assert(phase_valid(key, state) && meta.key.first < l / 2) by {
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
            &&& custody.phase@.freeze_link_point == Some(custody.link_point@)
            &&& custody.phase@.freeze_successor_loc == Some(claim.sample().successor_cell)
            &&& custody.phase@.freeze_meta == Some(meta)
            &&& custody.phase@.installed_epoch.is_none()
            &&& custody.phase@.staged_gen.is_none()
            &&& custody.phase@.staged_lease.is_none()
            &&& custody.phase@.staged_view.is_none()
            &&& custody.phase@.staged_meta.is_none()
            &&& custody.phase@.link_published.is_none()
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
            &&& custody.share.valid(meta.share_id, remaining((link_slot + 1) as nat))
            &&& custody.share.resource() == meta.owner
            &&& custody.link_right.position == sample.tail.1@.1 / 2
            &&& S::link_cell_vacant(slots, link_slot, custody.cell)
            &&& custody.successor.loc() == meta.owner.1@.chunk_value().successor_location()
            &&& custody.successor.loc() == claim.sample().successor_cell
            &&& custody.successor.hist().is_max_timestamp(custody.successor_empty)
            &&& custody.successor.hist().get_value(custody.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
            &&& sees_latest(custody.successor, seen@, custody.successor_empty)
            &&& custody.link_point@.loc() == claim.sample().link_slot
            &&& custody.link_point@.loc() == slots[link_slot as int].link_location()
            &&& custody.link_point@.hist().get_value(custody.vacant_stamp) == Some(S::link_vacancy())
            &&& sees_latest(custody.link_point@, seen@, custody.vacant_stamp)
            &&& seen@.contains(custody.link_point@.hist().thread_view(custody.vacant_stamp))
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
    assert(prior_eg.life.is_some()
        && prior_eg.retired.is_none()
        && prior_eg.link_handoff.is_none()
        && prior_eg.instance == prior_meta.instance
        && Life::from_parts(prior_eg.life.unwrap()).instance == prior_meta.instance
        && Life::from_parts(prior_eg.life.unwrap()).key == guarded_key(prior_meta.key, prior_meta.owner, prior_meta.share_id)
        && Life::from_parts(prior_eg.life.unwrap()).valid()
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
        assert(active_gen_valid(key, prior_state));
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
    let tracked GenEntry {
        fixed, instance: entry_inst, life: opt_life, retired: opt_retired,
        link_point: _, link_word: _, successor: opt_succ, consumer_start, link_handoff,
    } = GenEntry::unpack(entry_parts);
    assert(opt_retired.is_none() && link_handoff.is_none());
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(opt_life.tracked_unwrap(), entry_inst.clone());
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
    if let Some((li, _)) = life.loaned_word {
        assert(life.hold() is Loaned);
        assert(life.consumed != link_pos);
        life.live_slots_differ(life.consumed, link_pos);
        assert(li != link_slot);
    }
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

    let ghost lp_snap = link_point;
    let tracked new_entry = GenEntry {
        fixed, instance: entry_inst, life: Some(life.pack()), retired: opt_retired,
        link_point: Ghost(Some(lp_snap)),
        link_word: Some(link_point), successor: None, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(g_old, new_entry.pack());
    assert(GenEntry::from_parts(state.generations[g_old]) == new_entry);
    assert(Life::from_parts(new_entry.life.unwrap()) == life);
    assert(life.consumed == old_life.consumed && life.vacated == old_life.vacated);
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
        freeze_link_point: Some(lp_snap),
        freeze_successor_loc: Some(claim.sample().successor_cell),
        freeze_meta: Some(meta),
        installed_epoch: None,
        staged_gen: None,
        staged_lease: None,
        staged_view: None,
        staged_meta: None,
        link_published: None,
        epoch_reuse_floor: 2 * meta.key.first,
    });
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    commit_freeze_words_and_phase(
        key, prior_state, *state, g_old, meta, current, tail_stamp, write_stamp,
        l, epoch_stamp, before, seen@, event.load_message_view, event.store_message_view,
    );
    commit_freeze_gen_entries(
        key, prior_state, *state, g_old, old_life, life, lp_snap,
        current, write_stamp, event.store_message_view, l,
    );
    assert(life.with_link_word(Some(lp_snap)).all_points() =~= old_life.all_points());
    assert(life.with_link_word(Some(lp_snap)).messages =~= old_life.messages);
    commit_freeze_aux_inv(
        key, prior_state, *state, g_old, old_life, life, lp_snap,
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
        link_point: Ghost(lp_snap),
        vacant_stamp,
        successor: succ,
        successor_empty: meta.successor_empty,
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
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let g = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[g]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(g)
            &&& (g == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (g == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            assert(prior_state.tails@.positions().contains_key(s));
            assert(prior_state.ledger@.has_tail(s));
            assert(ledger.has_tail(s));
            assert(state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s));
        };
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
        if eg.life.is_some() {
            let lx = Life::from_parts(eg.life.unwrap());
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
        }
    };
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations));
    assert(epoch_reuse_valid(key, *state)) by {
        reveal(initial_epoch_limit);
        let head = HeadRight::from_parts(state.head);
        assert(prior_state.phase_auth@.epoch_reuse_floor <= l);
        assert forall |e: nat| #[trigger] epochs_after.positions().contains_key(e) implies {
            epochs_after.positions()[e] <= l + 2 * (key.slots as int - 1)
            || exists |h: nat| #[trigger] head.positions().contains_key(h)
                && epochs_after.positions()[e] <= head.positions()[h] + key.words.window()
                && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
                && seen_by(head.word(), state.epoch.hist().thread_view(e), h)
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

/// Readiness predicate for publishing `LINK` and staging `g_new` inside `LiveShared<T, S>`.
pub(in crate::queues) open spec fn mp_link_payload_ready<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    share: Frac<LiveLease<T, S>>,
    payload: MpLinkPayload<T, S>,
    slot_idx: int,
    seen: ThreadView,
) -> bool {
    let l = payload.claim.sample().logical_tail;
    let old_meta = payload.old_meta;
    let meta_new = payload.meta_new;
    let old_slots = old_meta.owner.1@.chunk_value().slot_values();
    let new_slots = meta_new.owner.1@.chunk_value().slot_values();
    &&& !key.words.bounded()
    &&& payload.phase.id() == key.phase_id
    &&& payload.claim.sample().tail == key.words.tail()
    &&& payload.claim.installed().is_some()
    &&& payload.claim.linked().is_none()
    &&& payload.phase@.frozen_at == Some(l)
    &&& payload.phase@.freeze_stamp == Some(payload.claim.freeze().load_timestamp + 1)
    &&& payload.phase@.freeze_ticket == Some(payload.claim.sample().ticket)
    &&& payload.phase@.freeze_view == Some(payload.claim.freeze().store_message_view)
    &&& payload.phase@.freeze_link_point == Some(payload.link_point)
    &&& payload.phase@.freeze_successor_loc == Some(payload.claim.sample().successor_cell)
    &&& payload.phase@.freeze_meta == Some(old_meta)
    &&& payload.phase@.installed_epoch == Some((payload.claim.installed().unwrap().0.timestamp, payload.claim.installed().unwrap().1))
    &&& payload.phase@.staged_gen == Some(payload.new_gen)
    &&& payload.phase@.staged_lease == Some(meta_new.owner.1@)
    &&& payload.phase@.staged_view == Some(payload.staged_view)
    &&& payload.phase@.staged_meta.is_none()
    &&& payload.phase@.link_published.is_none()
    &&& seen.contains(key.base)
    &&& seen.contains(payload.claim.freeze().store_message_view)
    &&& seen.contains(payload.claim.installed().unwrap().1)
    &&& seen.contains(payload.staged_view)
    &&& seen.contains(old_meta.owner.1@.initialized_at())
    &&& seen.contains(payload.link_right.thread_view())
    &&& seen.contains(payload.cell.thread_view())
    &&& seen.contains(payload.succ_stored_at)
    &&& seen.contains(meta_new.key.initial)
    &&& seen.contains(meta_new.owner.1@.initialized_at())
    &&& seen.contains(payload.consumer_start_new.thread_view())
    &&& 0 <= slot_idx < key.slots
    &&& old_meta.key.slots() == key.slots
    &&& old_meta.key.index(l / 2) as int == slot_idx
    &&& share.valid(old_meta.share_id, remaining((slot_idx + 1) as nat))
    &&& share.resource() == old_meta.owner
    &&& payload.link_right.value().position == l / 2
    &&& S::link_cell_vacant(old_slots, slot_idx as usize, payload.cell.value())
    &&& payload.link_point.loc() == payload.claim.sample().link_slot
    &&& payload.link_point.loc() == old_slots[slot_idx].link_location()
    &&& payload.link_point.hist().get_value(payload.vacant_stamp) == Some(S::link_vacancy())
    &&& sees_latest(payload.link_point, seen, payload.vacant_stamp)
    &&& seen.contains(payload.link_point.hist().thread_view(payload.vacant_stamp))
    &&& payload.staged_link.source().is_none()
    &&& payload.staged_link.write().slot == payload.link_point.loc()
    &&& payload.staged_link.write().activation.is_none()
    &&& payload.staged_link.write().cell.matches(payload.successor)
    &&& payload.staged_link.write().cell.loc() == payload.claim.sample().successor_cell
    &&& payload.staged_link.write().cell.stamp() == payload.succ_stamp
    &&& payload.staged_link.write().cell.stored_at() == payload.succ_stored_at
    &&& payload.successor.loc() == payload.claim.sample().successor_cell
    &&& payload.successor.hist().is_max_timestamp(payload.succ_stamp)
    &&& payload.successor.hist().get_value(payload.succ_stamp) == Some(meta_new.pointer)
    &&& payload.successor.get_timestamp(payload.succ_stored_at) matches Some(sf) && payload.succ_stamp <= sf
    &&& meta_new.owner.0 == Some(meta_new.owner.1@)
    &&& meta_new.owner.1@.binds(meta_new.pointer)
    &&& new_slots.len() == key.slots
    &&& meta_new.owner.1@.chunk_value().terminal_empty()
    &&& meta_new.owner.1@.chunk_value().recycle_view().is_none()
    &&& S::accepts(meta_new.key, new_slots)
    &&& meta_new.key.first == l / 2 && meta_new.key.slots() == key.slots
    &&& forall |i: int| 0 <= i < key.slots ==> #[trigger] meta_new.key.cells[i] == S::physical_cell(new_slots[i])
    &&& meta_new.key.empty == S::link_vacancy() && S::is_link(meta_new.key.link)
    &&& meta_new.instance == payload.life_new.instance
    &&& meta_new.born_tail_stamp == payload.claim.freeze().load_timestamp + 2
    &&& meta_new.born_epoch_stamp == payload.claim.installed().unwrap().0.timestamp
    &&& payload.life_new.valid() && payload.life_new.loaned_word.is_none()
    &&& payload.life_new.key == guarded_key(meta_new.key, meta_new.owner, meta_new.share_id)
    &&& payload.life_new.consumed == l / 2 && payload.life_new.end == l / 2 && payload.life_new.frozen.is_none()
    &&& payload.life_new.floor == meta_new.key.initial
    &&& payload.succ_new.loc() == meta_new.owner.1@.chunk_value().successor_location()
    &&& payload.succ_new.hist().is_max_timestamp(meta_new.successor_empty)
    &&& payload.succ_new.hist().get_value(meta_new.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
    &&& sees_latest(payload.succ_new, seen, meta_new.successor_empty)
    &&& payload.consumer_start_new.value().0.valid(meta_new.share_id, remaining(key.slots))
    &&& payload.consumer_start_new.value().0.resource() == meta_new.owner
    &&& payload.consumer_start_new.value().1.id() == meta_new.key.reader
    &&& payload.consumer_start_new.value().1@ == (Reader {
        consumed: l / 2, floor: meta_new.key.initial, hold: Hold::Free, taken: None, lent: None,
    })
    &&& mp_entry_right_valid(
        payload.consumer_start_new.value().2, meta_new, key.words.head(),
        payload.consumer_start_new.thread_view(),
    )
}

/// Intermediate invariant held across the atomic LINK Release store inside `publish_mp_link`.
pub(in crate::queues) closed spec fn mp_link_rest_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    payload: MpLinkPayload<T, S>,
    link_point: AtomicPointsTo<Marker<S>>,
    write: SuccessorWrite<Chunk<T, S>>,
    share: Frac<LiveLease<T, S>>,
    orig_seen: ThreadView,
    before: ThreadView,
    rest: MpLinkRest<T, S>,
) -> bool {
    let slot_idx = payload.old_meta.key.index(payload.claim.sample().logical_tail / 2) as int;
    &&& live_inv(key, rest.prior_state)
    &&& mp_link_payload_ready(key, share, payload, slot_idx, orig_seen)
    &&& before.contains(orig_seen)
    &&& rest.old_gen == rest.prior_state.ledger@.generation_at(rest.prior_state.tails@.tip())
    &&& rest.prior_state.generations.contains_key(rest.old_gen)
    &&& rest.state == (LiveState {
        generations: rest.prior_state.generations.remove(rest.old_gen),
        ..rest.prior_state
    })
    &&& rest.old_entry == (GenEntry {
        link_word: None,
        ..GenEntry::from_parts(rest.prior_state.generations[rest.old_gen])
    })
    &&& GenEntry::from_parts(rest.prior_state.generations[rest.old_gen]).link_word == Some(link_point)
    &&& rest.phase == payload.phase
    &&& rest.claim == payload.claim
    &&& rest.link_right == payload.link_right
    &&& rest.cell == payload.cell
    &&& rest.successor == payload.successor
    &&& rest.life_new == payload.life_new
    &&& rest.succ_new == payload.succ_new
    &&& rest.consumer_start_new == payload.consumer_start_new
    &&& rest.old_meta == payload.old_meta
    &&& rest.new_gen == payload.new_gen
    &&& rest.meta_new == payload.meta_new
    &&& rest.vacant_stamp == payload.vacant_stamp
    &&& rest.succ_stamp == payload.succ_stamp
    &&& rest.succ_stored_at == payload.succ_stored_at
    &&& rest.staged_view == payload.staged_view
    &&& rest.link_point == link_point
    &&& link_point == payload.link_point
    &&& write == payload.staged_link.write()
    &&& rest.prior_state.phase_auth@ == rest.phase@
}

/// Postcondition returned out of `publish_mp_link`.
pub(in crate::queues) open spec fn mp_link_out_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    payload: MpLinkPayload<T, S>,
    out: MpLinkOut<T, S>,
    orig_seen: ThreadView,
    after: ThreadView,
) -> bool {
    &&& after.contains(orig_seen)
    &&& after.contains(out.link_msg_view)
    &&& out.link_msg_view.contains(orig_seen)
    &&& out.phase.id() == key.phase_id
    &&& out.phase@ == (ResizePhase {
        staged_meta: Some(payload.meta_new),
        link_published: Some(out.link_msg_view),
        ..payload.phase@
    })
    &&& out.claim.sample() == payload.claim.sample()
    &&& out.claim.head() == payload.claim.head()
    &&& out.claim.freeze() == payload.claim.freeze()
    &&& out.claim.installed() == payload.claim.installed()
    &&& out.claim.linked() matches Some(rec) && {
        &&& rec.message_view == out.link_msg_view
        &&& rec.message_view.contains(payload.claim.installed().unwrap().1)
    }
}

/// Opens `LiveState` for the atomic LINK Release store inside `Publisher::publish_mp_link`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn open_mp_link_state<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked mut state: LiveState<T, S>,
    tracked payload: MpLinkPayload<T, S>,
    share: Frac<LiveLease<T, S>>,
    slot_idx: int,
    slot_loc: CellId,
    orig_seen: ThreadView,
    before: ThreadView,
) -> (tracked out: (
    AtomicPointsTo<Marker<S>>,
    StagedLink<Chunk<T, S>>,
    Ghost<nat>,
    Ghost<AtomicPointsTo<*mut Chunk<T, S>>>,
    MpLinkRest<T, S>,
))
    requires
        live_inv(key, state),
        mp_link_payload_ready(key, share, payload, slot_idx, orig_seen),
        0 <= slot_idx < share.resource().1@.chunk_value().slot_values().len(),
        before.contains(orig_seen),
        slot_loc == share.resource().1@.chunk_value().slot_values()[slot_idx].link_location(),
    ensures
        out.0.loc() == slot_loc,
        out.0.loc() == out.1.write().slot,
        out.1.write().cell.matches(out.3@),
        out.1.source().is_none(),
        before.contains(out.1.write().cell.stored_at()),
        sees_latest(out.0, before, out.2@),
        before.contains(out.0.hist().thread_view(out.2@)),
        out.0.hist().get_value(out.2@) == Some(S::link_vacancy()),
        mp_link_rest_valid(key, payload, out.0, out.1.write(), share, orig_seen, before, out.4),
{
    reveal(live_inv);
    let ghost prior_state = state;
    let tracked MpLinkPayload {
        phase, claim, link_right, cell, successor, staged_link, life_new, succ_new,
        consumer_start_new, old_gen: _, old_meta, new_gen, meta_new,
        vacant_stamp, succ_stamp, succ_stored_at, staged_view, link_point,
    } = payload;
    state.phase_auth.agree(&phase);
    let ghost g_old = state.ledger@.generation_at(state.tails@.tip());
    assert(state.generations.contains_key(g_old));
    let tracked old_parts = state.generations.tracked_remove(g_old);
    let tracked mut old_entry = GenEntry::unpack(old_parts);
    let tracked link_word = old_entry.link_word.tracked_take();
    assert(link_word == link_point);
    link_word.get_timestamp_monotonic(before, orig_seen);
    ThreadView::contains_trans(before, orig_seen, link_word.hist().thread_view(vacant_stamp));
    ThreadView::contains_trans(before, orig_seen, succ_stored_at);
    let ghost succ_snap = successor;
    let tracked rest = MpLinkRest {
        state, old_entry, phase, claim, link_right, cell, successor, life_new, succ_new,
        consumer_start_new, prior_state, old_gen: g_old, old_meta, new_gen, meta_new,
        vacant_stamp, succ_stamp, succ_stored_at, staged_view, link_point,
    };
    (link_word, staged_link, Ghost(vacant_stamp), Ghost(succ_snap), rest)
}

/// An earlier link still leads to the same successor and the same first reservation.
/// Only the last generation publishes a new link.
#[verifier::spinoff_prover]
proof fn link_keeps_earlier_entry<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, before: LiveState<T, S>, after: LiveState<T, S>, g: nat,
)
    requires
        gen_entry_valid(key, before, g),
        before.staged_next.is_none(),
        after.tail == before.tail,
        after.tails == before.tails,
        after.epoch == before.epoch,
        after.epochs == before.epochs,
        after.ledger == before.ledger,
        after.consumer_auth == before.consumer_auth,
        before.generations.contains_key(g),
        after.generations.contains_key(g),
        after.generations[g] == before.generations[g],
        forall |next: nat| #[trigger] before.generations.contains_key(next) ==> {
            let prior = GenEntry::from_parts(before.generations[next]);
            let current = GenEntry::from_parts(after.generations[next]);
            &&& after.generations.contains_key(next)
            &&& current.fixed == prior.fixed
            &&& current.consumer_start == prior.consumer_start
            &&& current.life == prior.life
        },
    ensures gen_entry_valid(key, after, g),
{
    reveal(gen_entry_valid_fields);
    let entry = GenEntry::from_parts(before.generations[g]);
    if entry.link_handoff.is_some() {
        let next = FrozenLinkHandoff::from_parts(entry.link_handoff.unwrap()).next_gen;
        assert(before.generations.contains_key(next));
        assert(after.generations.contains_key(next));
    }
}

/// Only the tip generation's LINK changes. Its payloads, intervals and recorded tails remain valid.
#[verifier::spinoff_prover]
proof fn preserve_link_history<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, old_gen: nat,
)
    requires
        live_inv(key, prior_state),
        old_gen == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        prior_state.staged_next.is_none(),
        state.tail == prior_state.tail,
        state.tails == prior_state.tails,
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.consumer_auth == prior_state.consumer_auth,
        state.ledger == prior_state.ledger,
        state.pub_table == prior_state.pub_table,
        state.pub_slots_map == prior_state.pub_slots_map,
        state.generations.dom() =~= prior_state.generations.dom(),
        prior_state.generations.contains_key(old_gen),
        forall |i: nat| i != old_gen && prior_state.generations.contains_key(i) ==>
            #[trigger] state.generations[i] == prior_state.generations[i],
        ({
            let before = GenEntry::from_parts(prior_state.generations[old_gen]);
            let after = GenEntry::from_parts(state.generations[old_gen]);
            &&& after.consumer_start == before.consumer_start
            &&& after.life == before.life
            &&& after.retired == before.retired
            &&& after.fixed == before.fixed
            &&& after.link_point == before.link_point
            &&& after.successor == before.successor
        }),
    ensures
        forall |gx: nat| gx != old_gen && #[trigger] state.generations.contains_key(gx)
            ==> gen_entry_valid(key, state, gx),
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
        tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations),
{
    reveal(live_inv);
    assert forall |next: nat| #[trigger] prior_state.generations.contains_key(next) implies {
        let prior = GenEntry::from_parts(prior_state.generations[next]);
        let current = GenEntry::from_parts(state.generations[next]);
        &&& state.generations.contains_key(next)
        &&& current.fixed == prior.fixed
        &&& current.consumer_start == prior.consumer_start
        &&& current.life == prior.life
    } by {
        if next != old_gen {
            assert(state.generations[next] == prior_state.generations[next]);
        }
    };
    assert forall |gx: nat| gx != old_gen && #[trigger] state.generations.contains_key(gx)
        implies gen_entry_valid(key, state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        link_keeps_earlier_entry(key, prior_state, state, gx);
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh1) ==> FrozenLinkHandoff::from_parts(lh1).next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(g2 <= old_gen) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g2));
            };
            assert(g1 != old_gen);
            assert(state.generations[g1] == prior_state.generations[g1]);
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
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
}

/// Commits the atomic LINK Release store inside `Publisher::publish_mp_link`, installing
/// `FrozenLinkHandoff` on `g_old` and staging `g_new` in `state.staged_next`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_publish_mp_link<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    payload: MpLinkPayload<T, S>,
    prior_link_word: AtomicPointsTo<Marker<S>>,
    write: SuccessorWrite<Chunk<T, S>>,
    share: Frac<LiveLease<T, S>>,
    orig_seen: ThreadView,
    before: ThreadView,
    after: ThreadView,
    tracked link_word: AtomicPointsTo<Marker<S>>,
    tracked link_share: Released<Frac<LiveLease<T, S>>>,
    tracked publication: LinkPublication<Chunk<T, S>, Marker<S>>,
    tracked rest: MpLinkRest<T, S>,
) -> (tracked out: (LiveState<T, S>, MpLinkOut<T, S>))
    requires
        mp_link_rest_valid(key, payload, prior_link_word, write, share, orig_seen, before, rest),
        loan::valid(link_share),
        loan::value(link_share) == share,
        before.contains(link_share.0.thread_view()),
        publication.successor() == write,
        S::is_link(publication.marker()),
        publication.recorded_by(link_word),
        publication.receipt().order == Ordering::Release,
        sees_latest(link_word, after, publication.receipt().timestamp),
        store_release(
            prior_link_word, link_word, before, after,
            publication.marker(), publication.receipt().timestamp, publication.receipt().message_view,
        ),
    ensures
        live_inv(key, out.0),
        mp_link_out_valid(key, payload, out.1, orig_seen, after),
{
    reveal(live_inv);
    let tracked MpLinkRest {
        mut state, mut old_entry, mut phase, mut claim, link_right, cell, successor,
        life_new, succ_new, consumer_start_new, prior_state, old_gen, old_meta,
        new_gen, meta_new, vacant_stamp: _, succ_stamp, succ_stored_at, staged_view, link_point,
    } = rest;
    let ghost tip = prior_state.tails@.tip();
    let ghost l = claim.sample().logical_tail;
    let ghost pub_msg = publication.receipt().message_view;
    prior_state.tails@.positions_cover(prior_state.tail);
    assert(1 <= tip && prior_state.tails@.positions().contains_key((tip - 1) as nat));
    assert(prior_state.tail.hist().contains_timestamp(tip));
    assert(prior_state.tail.hist().contains_timestamp((tip - 1) as nat));
    assert(prior_state.tails@.positions()[(tip - 1) as nat] == l);
    assert(prior_state.tails@.positions()[tip] == l + RESIZING);
    assert(prior_state.tail.hist().value(tip) & RESIZING != 0);
    assert(l % 2 == 0);
    assert(prior_state.phase_auth@.freeze_view == Some(prior_state.tail.hist().thread_view(tip)));
    assert(claim.freeze().store_message_view == prior_state.tail.hist().thread_view(tip));
    assert(prior_state.tail.hist().thread_view(tip).contains(prior_state.tail.hist().thread_view((tip - 1) as nat)));
    assert(old_gen < new_gen);
    ThreadView::contains_strict_contains(after, before);
    assert(pub_msg == after);
    ThreadView::contains_trans(pub_msg, before, orig_seen);
    ThreadView::contains_trans(pub_msg, before, link_share.0.thread_view());
    ThreadView::contains_trans(pub_msg, orig_seen, key.base);
    ThreadView::contains_trans(pub_msg, orig_seen, claim.freeze().store_message_view);
    ThreadView::contains_trans(pub_msg, orig_seen, claim.installed().unwrap().1);
    ThreadView::contains_trans(pub_msg, orig_seen, staged_view);
    ThreadView::contains_trans(pub_msg, orig_seen, link_right.thread_view());
    ThreadView::contains_trans(pub_msg, orig_seen, cell.thread_view());
    ThreadView::contains_trans(pub_msg, orig_seen, succ_stored_at);
    ThreadView::contains_trans(pub_msg, orig_seen, meta_new.key.initial);
    ThreadView::contains_trans(pub_msg, orig_seen, meta_new.owner.1@.initialized_at());
    ThreadView::contains_trans(pub_msg, orig_seen, consumer_start_new.thread_view());
    ThreadView::contains_trans(pub_msg, claim.freeze().store_message_view,
        prior_state.tail.hist().thread_view((tip - 1) as nat));
    succ_new.get_timestamp_monotonic(pub_msg, orig_seen);

    claim.record_link(&publication, link_word);

    let tracked lh = FrozenLinkHandoff {
        link_right,
        link_share,
        cell,
        successor,
        succ_stamp,
        succ_stored_at,
        publication: Ghost(publication),
        next_gen: new_gen,
        freeze_stamp: tip,
    };
    let ghost old_entry_before = GenEntry::from_parts(prior_state.generations[old_gen]);
    assert(old_entry_before.fixed@ == old_meta);
    assert(old_entry_before.link_point@ == Some(link_point));
    assert(old_entry_before.life.is_some());
    assert(Life::from_parts(old_entry_before.life.unwrap()).frozen == Some(l / 2));
    old_entry.link_word = Some(link_word);
    old_entry.link_handoff = Some(lh.pack());
    state.generations.tracked_insert(old_gen, old_entry.pack());

    assert(!prior_state.generations.contains_key(new_gen)) by {
        reveal(gen_entry_valid_fields);
        if prior_state.generations.contains_key(new_gen) {
            assert(gen_entry_valid(key, prior_state, new_gen));
            assert(new_gen <= old_gen);
        }
    };
    let tracked inst_new = life_new.instance.clone();
    let tracked sn = StagedNext {
        generation: new_gen,
        fixed: Ghost(meta_new),
        instance: inst_new,
        life: life_new.pack(),
        successor: succ_new,
        consumer_start: Some(consumer_start_new),
        link_msg_view: pub_msg,
    };
    state.staged_next = Some(sn.pack());
    let ghost old_gen_map = all_gen_fixed_map(prior_state.generations, prior_state.staged_next);
    let ghost new_gen_map = all_gen_fixed_map(state.generations, state.staged_next);
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(old_gen_map =~= gen_fixed_map(prior_state.generations));
    assert(new_gen_map =~= old_gen_map.insert(new_gen, meta_new));
    observations::preserve_gen(state.gen_log, state.gen_log_inst, old_gen_map, new_gen, meta_new);

    state.phase_auth.update(&mut phase, ResizePhase {
        staged_meta: Some(meta_new),
        link_published: Some(pub_msg),
        ..prior_state.phase_auth@
    });

    assert(words_valid(key, state));
    assert(phase_valid(key, state)) by {
        assert(prior_state.consumer_auth@.gen_stamp <= old_gen);
        assert(state.consumer_auth@.gen_stamp < new_gen);
    };
    assert(consumer_valid(key, state)) by {
        let c = state.consumer_auth@;
        assert(prior_state.generations.contains_key(c.gen_stamp));
        assert(c.gen_stamp <= old_gen);
    };
    preserve_link_history(key, prior_state, state, old_gen);
    assert(gen_entry_valid(key, state, old_gen)) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, old_gen));
        let old_life = Life::from_parts(old_entry_before.life.unwrap());
        let full_old = old_life.with_link_word(Some(link_point));
        assert(full_old.valid());
        full_old.key.index_is_mod(l / 2);
        full_old.slot_words(full_old.key.index(l / 2));
        assert(link_word.loc() == old_meta.key.cells[old_meta.key.index(l / 2) as int]);
        assert(GenEntry::from_parts(state.generations[old_gen]) == old_entry);
        assert(FrozenLinkHandoff::from_parts(old_entry.link_handoff.unwrap()) == lh);
        assert(StagedNext::from_parts(state.staged_next.unwrap()) == sn);
        assert(!state.generations.contains_key(new_gen));
        assert(2 * (l / 2) == l);
        assert(prior_state.tail.hist().value((tip - 1) as nat) & RESIZING == 0);
        assert(meta_new.born_tail_stamp == tip + 1);
        assert(store_insert_history(
            link_point, link_word, publication.marker(), publication.receipt().timestamp, pub_msg,
        ));
    };
    assert(active_gen_valid(key, state));
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(state.snapshot(key) == prior_state.snapshot(key));
    assert(observer_valid(key, state));
    (state, MpLinkOut { phase, claim, link_msg_view: pub_msg })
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
    consumer_start_new: Option<ViewAt<ConsumerGenStart<T, S>>>,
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
        prior_state.staged_next.is_some(),
        state.staged_next.is_none(),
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
        state.consumer_auth@.gen_stamp <= g_new,
        consumer_start_new.is_some() <==> state.consumer_auth@.gen_stamp < g_new,
        state.ledger@.generation_at(write_stamp) == g_new,
        state.ledger@.knows(g_new),
        state.ledger@.identity(g_new) == meta_new.owner.1@,
        state.ledger@.has_tail(write_stamp),
        state.generations.contains_key(g_new),
        ({
            let new_after = GenEntry::from_parts(state.generations[g_new]);
            &&& new_after.fixed@ == meta_new
            &&& new_after.instance == meta_new.instance
            &&& new_after.life.is_some()
            &&& Life::from_parts(new_after.life.unwrap()) == life_new
            &&& new_after.retired.is_none()
            &&& new_after.link_point@ is None
            &&& new_after.link_word is None
            &&& new_after.successor == Some(succ_new)
            &&& new_after.consumer_start == consumer_start_new
            &&& new_after.link_handoff is None
        }),
        meta_new.owner.0 == Some(meta_new.owner.1@),
        meta_new.owner.1@.binds(meta_new.pointer),
        meta_new.owner.1@.chunk_value().slot_values().len() == key.slots,
        meta_new.owner.1@.chunk_value().terminal_empty(),
        meta_new.owner.1@.chunk_value().recycle_view().is_none(),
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
        consumer_start_new matches Some(cs) ==> {
            &&& before.contains(cs.thread_view())
            &&& cs.value().0.valid(meta_new.share_id, remaining(key.slots))
            &&& cs.value().0.resource() == meta_new.owner
            &&& cs.value().1.id() == meta_new.key.reader
            &&& cs.value().1@ == (Reader {
                consumed: meta_new.key.first, floor: meta_new.key.initial, hold: Hold::Free, taken: None, lent: None,
            })
            &&& mp_entry_right_valid(cs.value().2, meta_new, key.words.head(), cs.thread_view())
        },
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
    if let Some(cs) = consumer_start_new {
        ThreadView::contains_trans(store_view, before, cs.thread_view());
    }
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
proof fn commit_finish_gen_entry_old<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    gx: nat,
    g_old: nat,
    g_new: nat,
    l: int,
    next_val: i64,
    tail_stamp: nat,
    write_stamp: nat,
    before: ThreadView,
    store_view: ThreadView,
    link_msg_view: ThreadView,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        g_old == prior_state.ledger@.generation_at(tail_stamp),
        g_old < g_new,
        tail_stamp == prior_state.tails@.tip(),
        write_stamp == tail_stamp + 1,
        prior_state.generations.contains_key(gx),
        state.generations.contains_key(gx),
        state.generations[gx] == prior_state.generations[gx],
        gx != g_new,
        !prior_state.generations.contains_key(g_new),
        state.generations.dom() =~= prior_state.generations.dom().insert(g_new),
        prior_state.phase_auth@.link_published == Some(link_msg_view),
        prior_state.staged_next.is_some(),
        StagedNext::from_parts(prior_state.staged_next.unwrap()).generation == g_new,
        GenEntry::from_parts(state.generations[g_new]).fixed
            == StagedNext::from_parts(prior_state.staged_next.unwrap()).fixed,
        GenEntry::from_parts(state.generations[g_new]).fixed@.born_tail_stamp == write_stamp,
        GenEntry::from_parts(state.generations[g_new]).life matches Some(lp) && {
            let life = Life::from_parts(lp);
            &&& life.marks.contains_key(l / 2)
            &&& life.marks[l / 2]@.granted.contains(link_msg_view)
        },
        GenEntry::from_parts(state.generations[g_new]).fixed@.key.first == l / 2,
        GenEntry::from_parts(state.generations[g_new]).consumer_start
            == StagedNext::from_parts(prior_state.staged_next.unwrap()).consumer_start,
        state.staged_next.is_none(),
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + INCREMENT),
        store_insert_history(prior_state.tail, state.tail, next_val, write_stamp, store_view),
        store_view.contains(before),
        before.contains(link_msg_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.ledger@.generation_at(write_stamp) == g_new,
        forall |gy: nat| prior_state.ledger@.knows(gy) ==>
            #[trigger] state.ledger@.knows(gy) && state.ledger@.identity(gy) == prior_state.ledger@.identity(gy),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        forall |gy: nat| prior_state.generations.contains_key(gy) ==>
            #[trigger] state.generations[gy] == prior_state.generations[gy],
    ensures
        gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(gen_entry_valid(key, prior_state, gx));
    let eg_after = GenEntry::from_parts(state.generations[gx]);
    let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
    let f = eg_after.fixed@;
    assert(ledger.knows(gx));
    assert(ledger.has_tail(f.born_tail_stamp));
    prior_tails.positions_cover(prior_tail);
    assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
    assert(f.born_tail_stamp != write_stamp);
    assert(state.tail.hist().get(f.born_tail_stamp) == prior_tail.hist().get(f.born_tail_stamp));
    if gx == g_old && state.consumer_auth@.gen_stamp <= g_old {
        assert(phase_valid(key, prior_state));
        assert(eg_after.link_handoff.is_some());
    }
    if eg_after.life.is_some() {
        let l_after = Life::from_parts(eg_after.life.unwrap());
        let l_before = Life::from_parts(eg_before.life.unwrap());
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
    }
    if eg_after.link_handoff.is_some() {
        let lh = FrozenLinkHandoff::from_parts(eg_after.link_handoff.unwrap());
        let lw = eg_after.link_word.unwrap();
        assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
        assert(lh.freeze_stamp != write_stamp);
        assert(state.tail.hist().get(lh.freeze_stamp) == prior_tail.hist().get(lh.freeze_stamp));
        let prev_ts = (lh.freeze_stamp - 1) as nat;
        assert(prior_tail.hist().contains_timestamp(prev_ts));
        assert(prev_ts != write_stamp);
        assert(state.tail.hist().get(prev_ts) == prior_tail.hist().get(prev_ts));
        if prior_state.generations.contains_key(lh.next_gen) {
            assert(lh.next_gen != g_new);
            let next_f = GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed@;
            assert(prior_tail.hist().contains_timestamp(next_f.born_tail_stamp));
            assert(next_f.born_tail_stamp != write_stamp);
            assert(state.tail.hist().get(next_f.born_tail_stamp) == prior_tail.hist().get(next_f.born_tail_stamp));
        } else {
            assert(phase_valid(key, prior_state));
            assert(lh.next_gen == g_new);
            assert(state.generations.contains_key(g_new));
            let pub_msg = lh.publication@.receipt().message_view;
            assert(pub_msg == link_msg_view);
            assert(state.tail.hist().thread_view(write_stamp) == store_view);
            ThreadView::contains_trans(store_view, before, link_msg_view);
            lw.get_timestamp_monotonic(store_view, pub_msg);
        }
    }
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
    link_msg_view: ThreadView,
    life_new: LiveSlots<T, S>,
    meta_new: GenFixed<T, S>,
    succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    consumer_start_new: Option<ViewAt<ConsumerGenStart<T, S>>>,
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
        prior_state.phase_auth@.link_published == Some(link_msg_view),
        prior_state.staged_next.is_some(),
        StagedNext::from_parts(prior_state.staged_next.unwrap()).generation == g_new,
        StagedNext::from_parts(prior_state.staged_next.unwrap()).fixed@ == meta_new,
        StagedNext::from_parts(prior_state.staged_next.unwrap()).consumer_start == consumer_start_new,
        state.staged_next.is_none(),
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + INCREMENT),
        store_insert_history(prior_state.tail, state.tail, next_val, write_stamp, store_view),
        state.tail.hist().value(write_stamp) & RESIZING == 0,
        state.tail.get_timestamp(seen_view) matches Some(tf) && write_stamp <= tf,
        store_view.contains(before),
        seen_view.contains(before),
        before.contains(link_msg_view),
        before.contains(installed_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.epochs@.installed() == e_inst,
        state.epochs@.positions().contains_key(e_inst),
        state.epochs@.positions()[e_inst] == l + key.words.window(),
        state.epoch.get_timestamp(installed_view) matches Some(ef) && e_inst <= ef,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.consumer_auth@.gen_stamp <= g_new,
        consumer_start_new.is_some() <==> state.consumer_auth@.gen_stamp < g_new,
        state.ledger@.generation_at(write_stamp) == g_new,
        state.ledger@.knows(g_new),
        state.ledger@.identity(g_new) == meta_new.owner.1@,
        state.ledger@.has_tail(write_stamp),
        forall |gx: nat| prior_state.ledger@.knows(gx) ==>
            #[trigger] state.ledger@.knows(gx) && state.ledger@.identity(gx) == prior_state.ledger@.identity(gx),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom().insert(g_new),
        forall |gx: nat| prior_state.generations.contains_key(gx) ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        ({
            let new_after = GenEntry::from_parts(state.generations[g_new]);
            &&& new_after.fixed@ == meta_new
            &&& new_after.instance == meta_new.instance
            &&& new_after.life.is_some()
            &&& Life::from_parts(new_after.life.unwrap()) == life_new
            &&& new_after.retired.is_none()
            &&& new_after.link_point@ is None
            &&& new_after.link_word is None
            &&& new_after.successor == Some(succ_new)
            &&& new_after.consumer_start == consumer_start_new
            &&& new_after.link_handoff is None
        }),
        meta_new.owner.0 == Some(meta_new.owner.1@),
        meta_new.owner.1@.binds(meta_new.pointer),
        meta_new.owner.1@.chunk_value().slot_values().len() == key.slots,
        meta_new.owner.1@.chunk_value().terminal_empty(),
        meta_new.owner.1@.chunk_value().recycle_view().is_none(),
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
        consumer_start_new matches Some(cs) ==> {
            &&& before.contains(cs.thread_view())
            &&& cs.value().0.valid(meta_new.share_id, remaining(key.slots))
            &&& cs.value().0.resource() == meta_new.owner
            &&& cs.value().1.id() == meta_new.key.reader
            &&& cs.value().1@ == (Reader {
                consumed: meta_new.key.first, floor: meta_new.key.initial, hold: Hold::Free, taken: None, lent: None,
            })
            &&& mp_entry_right_valid(cs.value().2, meta_new, key.words.head(), cs.thread_view())
        },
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
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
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
            ThreadView::contains_trans(seen_view, before, link_msg_view);
            commit_finish_gen_entry_old(
                key, prior_state, state, gx, g_old, g_new, l, next_val, tail_stamp, write_stamp,
                before, store_view, link_msg_view,
            );
        }
    };
}

#[verifier::spinoff_prover]
proof fn commit_finish_intervals_and_pub<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    g_new: nat,
    l: int,
)
    requires
        live_inv(key, prior_state),
        g_old == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        g_old < g_new,
        !prior_state.generations.contains_key(g_new),
        prior_state.generations.contains_key(g_old),
        prior_state.phase_auth@.frozen_at == Some(l),
        prior_state.phase_auth@.staged_gen == Some(g_new),
        prior_state.phase_auth@.link_published.is_some(),
        l % 2 == 0,
        state.generations.contains_key(g_new),
        GenEntry::from_parts(state.generations[g_new]).fixed@.key.first == l / 2,
        GenEntry::from_parts(state.generations[g_new]).life matches Some(lp_new)
            && (forall |p: int| #[trigger] Life::from_parts(lp_new).marks.contains_key(p) ==>
                Life::from_parts(lp_new).state(p) is Claimed),
        state.generations.dom() =~= prior_state.generations.dom().insert(g_new),
        forall |gx: nat| prior_state.generations.contains_key(gx) ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        state.pub_table == prior_state.pub_table,
        state.pub_slots_map == prior_state.pub_slots_map,
    ensures
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
        } by {
            if g2 == g_new {
                assert(prior_state.generations.contains_key(g1));
                assert(g1 <= g_old) by {
                    reveal(gen_entry_valid_fields);
                    assert(gen_entry_valid(key, prior_state, g1));
                };
                if g1 == g_old {
                    reveal(gen_entry_valid_fields);
                    assert(gen_entry_valid(key, prior_state, g_old));
                    let e_old = GenEntry::from_parts(prior_state.generations[g_old]);
                    assert(GenEntry::from_parts(state.generations[g_old]) == e_old);
                    assert(gen_frozen(e_old) == Some(l / 2));
                    assert(gen_end(e_old) == l / 2 + 1);
                    assert(2 * e_old.fixed@.key.first < l);
                    assert(e_old.fixed@.key.first < l / 2);
                    if e_old.link_handoff.is_some() {
                        assert(FrozenLinkHandoff::from_parts(e_old.link_handoff.unwrap()).next_gen == g_new);
                    }
                } else {
                    assert(gen_intervals_valid(prior_state.generations));
                    let e1 = GenEntry::from_parts(state.generations[g1]);
                    let e_old = GenEntry::from_parts(prior_state.generations[g_old]);
                    assert(gen_frozen(e1) matches Some(fr1) && fr1 <= e_old.fixed@.key.first);
                    assert(2 * e_old.fixed@.key.first < l);
                    if e1.link_handoff.is_some() {
                        assert(FrozenLinkHandoff::from_parts(e1.link_handoff.unwrap()).next_gen <= g_old < g_new);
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
                let slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let lx = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr) ==> p < fr)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            assert(prior_state.generations.contains_key(gp));
            assert(gp != g_new);
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            if gx != g_new {
                assert(prior_state.generations.contains_key(gx));
                assert(state.generations[gx] == prior_state.generations[gx]);
            }
        };
    };
}

/// Commits the reopening Release fetch_add inside `mp_finish_shared` (1 budget unit spent):
/// moves the already-staged `g_new` from `state.staged_next` into `state.generations`,
/// restores `take` & `phase_var`, and claims the resizer's own 1-item `LiveBatch` at `L / 2`.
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
        phase_tok@.staged_meta == Some(meta_new),
        phase_tok@.link_published == Some(claim.linked().unwrap().message_view),
        claim.installed().is_some(),
        claim.linked().is_some(),
        old(budget).instance_id() == key.cycle.id(),
        old(budget).count() >= RESIZING as nat,
        event.load_timestamp == claim.freeze().load_timestamp + 1,
        previous == claim.sample().ticket | RESIZING,
        wrapping_add(previous, RESIZING) & RESIZING == 0,
        before.contains(claim.freeze().store_message_view),
        before.contains(claim.linked().unwrap().message_view),
        before.contains(claim.installed().unwrap().1),
        event.store_message_view.contains(claim.installed().unwrap().1),
        progress.valid(old(state).tail),
        progress.tip() == event.load_timestamp + 1,
        progress.positions() == prior_state.tails@.positions().insert(
            progress.tip(), claim.sample().logical_tail + INCREMENT,
        ),
        update_success(prior_state.tail, old(state).tail, before, seen@,
            previous, wrapping_add(previous, RESIZING), Ordering::Release, event),
        take.id() == key.take_id.unwrap() && !take@.pending && before.contains(take@.view),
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
        observations::reopened(out.1),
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
    let ghost lmv = claim.linked().unwrap().message_view;
    let ghost next_val = wrapping_add(previous, RESIZING);

    resizing_is_set(claim.sample().ticket);
    release_update_facts(prior_tail, state.tail, before, seen@, previous, next_val, event);
    ThreadView::contains_trans(event.store_message_view, before, claim.installed().unwrap().1);
    ThreadView::contains_trans(before, lmv, phase_tok@.staged_view.unwrap());
    chunk_pt.get_timestamp_monotonic(before, phase_tok@.staged_view.unwrap());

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

    ThreadView::contains_trans(before, lmv, meta_new.key.initial);
    ThreadView::contains_trans(before, lmv, meta_new.owner.1@.initialized_at());
    assert(state.ledger@.staged() == Some(g_new));
    assert(state.ledger@.identity(g_new) == meta_new.owner.1@);
    let tracked mut ledger = ChunkGenerations::unpack_ledger(state.ledger);
    ledger.reopen(chunk_pt, prior_tail, state.tail, before, seen@, previous, next_val, event);
    assert(ledger.knows(g_new));
    assert(ledger.identity(g_new) == prior_state.ledger@.identity(g_new));
    assert(ledger.generation_at(write_stamp) == g_new);
    assert(g_old < g_new);

    let tracked sn_parts = state.staged_next.tracked_take();
    state.staged_next = None;
    let tracked StagedNext {
        generation: _, fixed: fixed_new, instance: inst_sn, life: life_parts_new,
        successor: succ_new, consumer_start: consumer_start_new, link_msg_view: _,
    } = StagedNext::unpack(sn_parts);
    assert(fixed_new@ == meta_new);
    let tracked mut life_new = Life::unpack(life_parts_new, inst_sn);
    let tracked winner = TailReservation {
        interval: (key.words.tail(), write_stamp, l, l + INCREMENT),
    };
    life_new.first_round_seen();
    if consumer_start_new.is_some() {
        ThreadView::contains_trans(before, lmv, consumer_start_new.unwrap().thread_view());
    }
    succ_new.get_timestamp_monotonic(before, lmv);
    ThreadView::contains_trans(seen@, before, meta_new.key.initial);
    ThreadView::contains_trans(seen@, before, meta_new.owner.1@.initialized_at());
    meta_new.key.index_is_mod(l / 2);
    assert(0 <= (l / 2) % meta_new.key.slots() < meta_new.key.slots()) by (nonlinear_arith)
        requires meta_new.key.slots() > 0;
    let tracked (slot_grant, vac) = ledger.claim_live_slot(
        &winner, g_new, meta_new.owner, &mut life_new, meta_new.key, meta_new.share_id, seen,
    );
    assert(forall |p: int| #[trigger] life_new.marks.contains_key(p) ==> life_new.state(p) is Claimed) by {
        assert(life_new.valid());
        assert(life_new.key.first == l / 2);
        assert(life_new.end == l / 2 + 1);
    };
    let tracked inst_new = life_new.instance.clone();
    let tracked batch_inst = inst_new.clone();
    let tracked new_entry = GenEntry {
        fixed: fixed_new,
        instance: inst_new,
        life: Some(life_new.pack()),
        retired: None,
        link_point: Ghost(None),
        link_word: None,
        successor: Some(succ_new),
        consumer_start: consumer_start_new,
        link_handoff: None,
    };
    assert(!prior_state.generations.contains_key(g_new));
    state.generations.tracked_insert(g_new, new_entry.pack());
    let ghost old_all_map = all_gen_fixed_map(prior_state.generations, prior_state.staged_next);
    let ghost new_all_map = all_gen_fixed_map(state.generations, state.staged_next);
    assert(new_all_map =~= old_all_map);
    let tracked gen_receipt = observations::register_gen(&mut state.gen_log, &state.gen_log_inst, new_all_map, g_new, meta_new);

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
        freeze_meta: None,
        installed_epoch: None,
        staged_gen: None,
        staged_lease: None,
        staged_view: None,
        staged_meta: None,
        link_published: None,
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
        if prior_state.generations.contains_key(c.gen_stamp) {
            assert(c.gen_stamp <= g_old);
            assert(c.gen_stamp < g_new);
            if c.gen_stamp == g_old {
                let old_e = GenEntry::from_parts(prior_state.generations[g_old]);
                let old_l = Life::from_parts(old_e.life.unwrap());
                assert(c.gen_consumed == old_l.consumed);
                assert(old_l.frozen == Some(l / 2));
                assert(old_l.valid_with_link(old_e.link_point@)) by {
                    reveal(gen_entry_valid_fields);
                    assert(gen_entry_valid(key, prior_state, g_old));
                };
                assert(old_l.consumed <= l / 2);
            } else {
                assert(c.gen_consumed <= GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first);
                assert(2 * GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first <= l);
            }
        } else {
            assert(c.gen_stamp == g_new);
            assert(state.generations.contains_key(g_new));
            assert(c.gen_consumed == life_new.consumed);
            assert(c.gen_vacated == life_new.vacated);
        }
    };
    assert(RESIZING == 1) by (compute);
    assert(INCREMENT == 2) by (compute);
    progress.positions_cover(state.tail);
    commit_finish_gen_entries(
        key, prior_state, *state, g_old, g_new, l, next_val, tail_stamp, write_stamp, e_inst,
        before, seen@, event.store_message_view, claim.installed().unwrap().1, lmv,
        life_new, meta_new, succ_new, consumer_start_new,
    );
    commit_finish_intervals_and_pub(key, prior_state, *state, g_old, g_new, l);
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
    observations::record_reopening(end_read, state.tail);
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
    reveal(super::live::head_bounds_valid);
    observations::preserve_start_bound(
        state.head_bounds, state.head_bounds_inst, prior_head.word(), prior_head.positions(),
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
            let life = Life::from_parts(eg.life.unwrap());
            let c = prior_c;
            assert(eg.life.is_some() && life.valid() && life.key.slots() == key.slots
                && life.key.first == eg.fixed@.key.first && eg.fixed@.key.first <= life.consumed) by {
                reveal(gen_entry_valid_fields);
                assert(active_gen_valid(key, prior_state));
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
            state.epochs@.positions()[e] <= initial_epoch_limit(key, state.phase_auth@.epoch_reuse_floor)
            || exists |h: nat| #[trigger] head_after.positions().contains_key(h)
                && state.epochs@.positions()[e] <= head_after.positions()[h] + key.words.window()
                && state.epoch.hist().thread_view(e).contains(head_after.word().hist().thread_view(h))
                && seen_by(head_after.word(), state.epoch.hist().thread_view(e), h)
        } by {
            assert(epoch_reuse_valid(key, prior_state));
            if !(state.epochs@.positions()[e] <= initial_epoch_limit(key, state.phase_auth@.epoch_reuse_floor)) {
                let h = choose |h: nat| #[trigger] prior_head.positions().contains_key(h)
                    && state.epochs@.positions()[e] <= prior_head.positions()[h] + key.words.window()
                    && state.epoch.hist().thread_view(e).contains(prior_head.word().hist().thread_view(h))
                    && seen_by(prior_head.word(), state.epoch.hist().thread_view(e), h);
                prior_head.word().get_timestamp_loc(head_after.word(), state.epoch.hist().thread_view(e));
                assert(seen_by(head_after.word(), state.epoch.hist().thread_view(e), h));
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

#[verifier::spinoff_prover]
proof fn commit_lend_slot_pub_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g),
        state.generations.contains_key(g),
        state.generations.dom() =~= prior_state.generations.dom(),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        state.pub_table == prior_state.pub_table,
        state.pub_slots_map == prior_state.pub_slots_map,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(state.generations[g]);
            let lp = old_e.link_point@;
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& new_e.retired.is_none()
            &&& new_e.fixed == old_e.fixed
            &&& new_e.link_point == old_e.link_point
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& before_life.valid_with_link(lp)
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.consumed == before_life.consumed
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.points == before_life.points
            &&& after_life.messages == before_life.messages
            &&& before_life.records.contains_key(before_life.consumed)
            &&& after_life.reader@.lent == Some(before_life.records[before_life.consumed])
            &&& after_life.records == before_life.records.remove(before_life.consumed)
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(before_life.consumed)
            &&& after_life.state(before_life.consumed) is Loaned
            &&& after_life.marks[before_life.consumed].id() == before_life.marks[before_life.consumed].id()
            &&& after_life.marks[before_life.consumed]@.granted == before_life.marks[before_life.consumed]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != before_life.consumed ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
        }),
    ensures
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    reveal(pub_valid);
    let ghost pos = before_life.consumed;
    let ghost lp = GenEntry::from_parts(prior_state.generations[g]).link_point@;
    assert(after_life.with_link_word(lp).all_points() =~= before_life.with_link_word(lp).all_points());
    assert(after_life.with_link_word(lp).messages =~= before_life.with_link_word(lp).messages);
    assert(before_life.with_link_word(lp).valid());
    assert(!(before_life.state(pos) is Claimed));
    assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
        let (gp, mid, it, pv) = state.pub_table@[p];
        &&& 0 <= p
        &&& state.pub_slots_map.value().contains_key(p)
        &&& state.pub_slots_map.value()[p] == (gp, mid)
        &&& state.generations.contains_key(gp)
        &&& ({
            let eg = GenEntry::from_parts(state.generations[gp]);
            let slot = eg.fixed@.key.index(p);
            match (eg.life, eg.retired) {
                (Some(lp_p), None) => {
                    let lx = Life::from_parts(lp_p);
                    &&& eg.fixed@.key.first <= p < lx.end
                    &&& (lx.frozen matches Some(fr) ==> p < fr)
                    &&& lx.marks.contains_key(p)
                    &&& lx.marks[p].id() == mid
                    &&& pv.contains(lx.marks[p]@.granted)
                    &&& !(lx.state(p) is Claimed)
                    &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                    &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                    &&& (lx.state(p) is Loaned ==> (lx.messages[slot] matches Some(msg) && msg.message.contains(pv)))
                    &&& (lx.state(p) is Published ==> {
                        let full = lx.with_link_word(eg.link_point@);
                        &&& full.messages[slot] matches Some(msg)
                        &&& msg.message.contains(pv)
                        &&& (pv.contains(msg.message)
                            || (p == lx.consumed && lx.floor.contains(msg.message)))
                        &&& (
                            (full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                            || (p == lx.consumed
                                && (full.all_points()[slot].get_timestamp(lx.floor) matches Some(f)
                                    && msg.stamp <= f))
                        )
                    })
                },
                (None, Some(rp)) => {
                    let ret = RetiredLife::from_parts(rp);
                    &&& eg.fixed@.key.first <= p < ret.frozen
                    &&& ret.marks.contains_key(p)
                    &&& ret.marks[p].id() == mid
                    &&& pv.contains(ret.marks[p]@.granted)
                },
                _ => false,
            }
        })
    } by {
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
        let (gp, _, _, _) = state.pub_table@[p];
        if gp == g {
            assert(before_life.marks.contains_key(p));
            if p != pos {
                assert(after_life.marks[p] == before_life.marks[p]);
                assert(after_life.state(p) == before_life.state(p));
            } else {
                assert(before_life.records.contains_key(pos));
                assert(after_life.state(pos) is Loaned);
                assert(!after_life.records.contains_key(pos));
            }
        }
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
        let eg = GenEntry::from_parts(state.generations[gx]);
        eg.life matches Some(lp_x) ==> {
            let lx = Life::from_parts(lp_x);
            forall |p: int| #[trigger] lx.marks.contains_key(p)
                && !(lx.state(p) is Claimed)
                && Some(p) != lx.frozen
                ==> state.pub_table@.contains_key(p)
        }
    } by {
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
        assert(prior_state.generations.contains_key(gx));
        if gx == g {
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                && !(after_life.state(p) is Claimed)
                && Some(p) != after_life.frozen
                implies state.pub_table@.contains_key(p) by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                } else {
                    assert(!(before_life.state(pos) is Claimed));
                }
                assert(prior_state.pub_table@.contains_key(p));
            };
        }
    };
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
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == before_life.consumed
            &&& after_life.floor == after_acq
            &&& after_acq.contains(before_life.floor)
            &&& before_life.records.contains_key(before_life.consumed)
            &&& after_life.reader@.lent == Some(before_life.records[before_life.consumed])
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
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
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
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(before_life.valid_with_link(GenEntry::from_parts(prior_state.generations[g]).link_point@)) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    commit_lend_slot_pub_valid(key, prior_state, *state, g, before_life, after_life);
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

/// A successful take removes one loan and leaves every other publication intact.
pub(in crate::queues) open spec fn retires_loaned_slot<T, S: SlotStorage<T>>(
    prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>, cover_view: ThreadView,
) -> bool {
    let old_e = GenEntry::from_parts(prior_state.generations[g]);
    let new_e = GenEntry::from_parts(state.generations[g]);
    let lp = old_e.link_point@;
    let slot = before_life.key.index(before_life.consumed);
    &&& old_e.life.is_some()
    &&& new_e.life.is_some()
    &&& before_life == Life::from_parts(old_e.life.unwrap())
    &&& after_life == Life::from_parts(new_e.life.unwrap())
    &&& state == (LiveState { generations: state.generations, ..prior_state })
    &&& state.generations =~= prior_state.generations.insert(g, (
        (old_e.fixed, old_e.instance),
        (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
            (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
    ))
    &&& after_life.valid_with_link(lp)
    &&& before_life.loaned_word.is_none()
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
    &&& before_life.state(before_life.consumed) is Loaned
    &&& cover_view.contains(before_life.marks[before_life.consumed]@.granted)
    &&& Some(before_life.consumed) != before_life.frozen
    &&& after_life.state(before_life.consumed) is Retired
    &&& after_life.reader@.lent.is_none()
    &&& after_life.marks[before_life.consumed].id() == before_life.marks[before_life.consumed].id()
    &&& after_life.marks[before_life.consumed]@.granted == before_life.marks[before_life.consumed]@.granted
    &&& forall |p: int| before_life.marks.contains_key(p) && p != before_life.consumed ==>
        #[trigger] after_life.marks[p] == before_life.marks[p]
    &&& forall |i: usize| i < before_life.key.slots() && i != slot ==>
        #[trigger] after_life.with_link_word(lp).all_points()[i]
            == before_life.with_link_word(lp).all_points()[i]
        && after_life.with_link_word(lp).messages[i]
            == before_life.with_link_word(lp).messages[i]
}

#[verifier::spinoff_prover]
proof fn retire_loaned_slot_publications<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>, cover_view: ThreadView,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g), g == prior_state.consumer_auth@.gen_stamp,
        retires_loaned_slot(prior_state, state, g, before_life, after_life, cover_view),
    ensures
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    assert(state.generations.dom() =~= prior_state.generations.dom());
    let old_e = GenEntry::from_parts(prior_state.generations[g]);
    assert(before_life.key.slots() == old_e.fixed@.key.slots()) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    let pos = before_life.consumed;
    let slot = before_life.key.index(pos);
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
                let p_slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let lx = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr) ==> p < fr)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[p_slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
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
                        let full_after = after_life.with_link_word(lp);
                        let old_msg = full_before.messages[p_slot].unwrap();
                        let released = prior_state.pub_table@[p].3;
                        assert(old_e.fixed@.key.index(p) == p_slot);
                        assert(prior_state.pub_table@.contains_key(p));
                        assert(before_life.state(p) is Published);
                        assert(released.contains(old_msg.message));
                        assert(full_after.all_points()[p_slot] == full_before.all_points()[p_slot]);
                        assert(full_after.messages[p_slot] == full_before.messages[p_slot]);
                        assert(full_before.all_points()[p_slot].get_timestamp(released) matches Some(f) && old_msg.stamp <= f);
                    }
                } else {
                    assert(after_life.state(pos) is Retired);
                }
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            assert(prior_state.generations.contains_key(gx));
            if gx == g {
                assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                    && !(after_life.state(p) is Claimed)
                    && Some(p) != after_life.frozen
                    implies state.pub_table@.contains_key(p) by {
                    assert(before_life.marks.contains_key(p));
                    if p != pos {
                        assert(after_life.marks[p] == before_life.marks[p]);
                    } else {
                        assert(before_life.valid_with_link(GenEntry::from_parts(prior_state.generations[g]).link_point@)) by {
                            reveal(gen_entry_valid_fields);
                            assert(gen_entry_valid(key, prior_state, g));
                        };
                        assert(!(before_life.state(pos) is Claimed));
                    }
                    assert(prior_state.pub_table@.contains_key(p));
                };
            }
        };
    };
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
        old(state).generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        retires_loaned_slot(prior_state, *old(state), g, before_life, after_life, cover_view),
    ensures
        live_inv(key, *final(state)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@.head_tip == old(consumer_tok)@.head_tip,
        final(consumer_tok)@.head_pos == old(consumer_tok)@.head_pos,
        final(consumer_tok)@.head_view == old(consumer_tok)@.head_view,
        final(consumer_tok)@.gen_stamp == old(consumer_tok)@.gen_stamp,
        final(consumer_tok)@.gen_consumed == before_life.consumed + 1,
        final(state).pub_table == prior_state.pub_table,
        final(state).consumer_auth@.gen_consumed == prior_state.consumer_auth@.gen_consumed + 1,
        prior_state.pub_table@[before_life.consumed].0 == g,
        prior_state.pub_table@[before_life.consumed].1 == before_life.marks[before_life.consumed].id(),
        before_life.reader@.lent matches Some(record) ==>
            prior_state.pub_table@[before_life.consumed].2 == S::item(record.0),
        super::fifo::removals(final(state).pub_table@, final(state).consumer_auth@.gen_consumed)
            == super::fifo::removals(prior_state.pub_table@, prior_state.consumer_auth@.gen_consumed).push(
                super::fifo::entry(prior_state.pub_table@, before_life.consumed),
            ),
        final(consumer_tok)@.gen_vacated == after_life.vacated,
        final(consumer_tok)@.gen_cover_view == cover_view,
        !final(consumer_tok)@.word_loaned,
        final(consumer_tok)@.word_loan_hist.is_none(),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    retire_loaned_slot_publications(key, prior_state, *state, g, before_life, after_life, cover_view);
    state.consumer_auth.agree(consumer_tok);
    let ghost prior_c = prior_state.consumer_auth@;
    let ghost pos = before_life.consumed;
    super::live::retiring_publication(key, prior_state, g, before_life);
    super::fifo::remove(prior_state.pub_table@, pos);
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
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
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
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(gen_intervals_valid(prior_state.generations));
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
        GenEntry::from_parts(state.generations[g]).life matches Some(lp)
            && Life::from_parts(lp).frozen == Some(consumed),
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
                let g_next = FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap()).next_gen;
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
    let ghost lh = FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap());
    let ghost g_next = lh.next_gen;
    assert(state.generations.contains_key(g_next)) by {
        if !state.generations.contains_key(g_next) {
            assert(state.staged_next.is_some());
            assert(phase_valid(key, state));
            let ghost sn = StagedNext::from_parts(state.staged_next.unwrap());
            assert(sn.generation == g_next);
            assert(lh.freeze_stamp == state.tails@.tip());
            assert(state.tails@.positions()[state.tails@.tip()] == 2 * consumed + 1);
            assert(loaded_ts <= state.tails@.tip());
            if loaded_ts < state.tails@.tip() {
                assert(state.tails@.positions()[loaded_ts] < state.tails@.positions()[state.tails@.tip()]);
            }
            assert(false);
        }
    };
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

#[verifier::spinoff_prover]
proof fn commit_cross_link_intervals_and_pub<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    old_life: LiveSlots<T, S>,
    retired: RetiredLife,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(g),
        prior.generations.contains_key(g_next),
        g < g_next,
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life
            &&& e_old_b.retired.is_none()
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired
            &&& e_old_a.link_handoff.is_none()
            &&& old_life.frozen == Some(fr)
            &&& old_life.end == fr + 1
            &&& retired.frozen == fr
            &&& retired.marks == old_life.marks
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& e_next_a.fixed == e_next_b.fixed
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
        }),
        state.pub_table == prior.pub_table,
        state.pub_slots_map == prior.pub_slots_map,
    ensures
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr1)
            &&& f1.key.first < fr1 <= f2.key.first
            &&& gen_end(e1) == fr1 + 1
            &&& (e1.link_handoff matches Some(lh1) ==> FrozenLinkHandoff::from_parts(lh1).next_gen <= g2)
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
                let p_slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let lx = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr1) ==> p < fr1)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[p_slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(retired.marks == old_life.marks);
                assert(retired.frozen == fr);
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            assert(prior.generations.contains_key(gx));
        };
    };
}

#[verifier::spinoff_prover]
proof fn commit_cross_link_pre_facts<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    g: nat,
    g_next: nat,
    loaded_ts: nat,
    after_view: ThreadView,
)
    requires
        live_inv(key, prior),
        !key.words.bounded(),
        g == prior.consumer_auth@.gen_stamp,
        prior.generations.contains_key(g),
        prior.generations.contains_key(g_next),
        g < g_next <= prior.ledger@.generation_at(prior.tails@.tip()),
        ({
            let eg = GenEntry::from_parts(prior.generations[g]);
            let eg_next = GenEntry::from_parts(prior.generations[g_next]);
            &&& eg.life matches Some(lp)
                && Life::from_parts(lp).frozen == Some(prior.consumer_auth@.gen_consumed)
                && Life::from_parts(lp).loaned_word.is_none()
            &&& eg.link_handoff.is_some()
            &&& FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap()).next_gen == g_next
            &&& eg_next.consumer_start.is_some()
            &&& prior.tails@.positions().contains_key(loaded_ts)
            &&& eg_next.fixed@.born_tail_stamp <= loaded_ts
            &&& after_view.contains(prior.tail.hist().thread_view(loaded_ts))
        }),
    ensures
        ({
            let active_g = prior.ledger@.generation_at(prior.tails@.tip());
            let fr = prior.consumer_auth@.gen_consumed;
            let eg_before = GenEntry::from_parts(prior.generations[g]);
            let eg_next_before = GenEntry::from_parts(prior.generations[g_next]);
            let f_next = eg_next_before.fixed@;
            let born_ts = f_next.born_tail_stamp;
            let lh = FrozenLinkHandoff::from_parts(eg_before.link_handoff.unwrap());
            let pub_msg = lh.publication@.receipt().message_view;
            let cs_va = eg_next_before.consumer_start.unwrap();
            let l_next = Life::from_parts(eg_next_before.life.unwrap());
            let l_old = Life::from_parts(eg_before.life.unwrap());
            &&& words_valid(key, prior)
            &&& logs_valid(key, prior)
            &&& prior.consumer_auth.id() == key.consumer_id
            &&& g_next != key.first_gen
            &&& eg_before.fixed@.key.first < fr
            &&& eg_before.retired.is_none()
            &&& eg_before.successor.is_none()
            &&& eg_before.instance == eg_before.fixed@.instance
            &&& eg_before.link_point@.is_some()
            &&& eg_before.link_word.is_some()
            &&& l_old.instance == eg_before.fixed@.instance
            &&& l_old.key == guarded_key(eg_before.fixed@.key, eg_before.fixed@.owner, eg_before.fixed@.share_id)
            &&& l_old.valid_with_link(eg_before.link_point@)
            &&& l_old.end == fr + 1
            &&& l_old.key.reader == eg_before.fixed@.key.reader
            &&& l_old.reader.id() == eg_before.fixed@.key.reader
            &&& all_gen_fixed_map(prior.generations, prior.staged_next)[g] == eg_before.fixed@
            &&& all_gen_fixed_map(prior.generations, prior.staged_next)[g_next] == f_next
            &&& eg_next_before.life.is_some()
            &&& f_next.key.first == fr
            &&& prior.tails@.positions().contains_key(born_ts)
            &&& prior.tails@.positions()[born_ts] == 2 * f_next.key.first + INCREMENT
            &&& prior.tail.hist().value(born_ts) & RESIZING == 0
            &&& prior.tail.hist().thread_view(born_ts).contains(f_next.key.initial)
            &&& prior.tail.hist().thread_view(born_ts).contains(f_next.owner.1@.initialized_at())
            &&& prior.tail.hist().thread_view(born_ts).contains(pub_msg)
            &&& pub_msg.contains(lh.succ_stored_at)
            &&& lh.successor.loc() == eg_before.fixed@.owner.1@.chunk_value().successor_location()
            &&& lh.successor.hist().is_max_timestamp(lh.succ_stamp)
            &&& lh.successor.hist().get_value(lh.succ_stamp) == Some(f_next.pointer)
            &&& (lh.successor.get_timestamp(lh.succ_stored_at) matches Some(sf) && lh.succ_stamp <= sf)
            &&& prior.tail.hist().thread_view(born_ts).contains(cs_va.thread_view())
            &&& cs_va.value().0.valid(f_next.share_id, remaining(key.slots))
            &&& cs_va.value().0.resource() == f_next.owner
            &&& cs_va.value().1.id() == f_next.key.reader
            &&& cs_va.value().1@ == (Reader { consumed: f_next.key.first, floor: f_next.key.initial, hold: Hold::Free, taken: None, lent: None })
            &&& mp_entry_right_valid(cs_va.value().2, f_next, key.words.head(), cs_va.thread_view())
            &&& f_next.owner.0 == Some(f_next.owner.1@)
            &&& f_next.owner.1@.binds(f_next.pointer)
            &&& f_next.owner.1@.chunk_value().slot_values().len() == key.slots
            &&& f_next.key.slots() == key.slots
            &&& eg_next_before.instance == f_next.instance
            &&& l_next.instance == f_next.instance
            &&& l_next.key == guarded_key(f_next.key, f_next.owner, f_next.share_id)
            &&& l_next.valid_with_link(eg_next_before.link_point@)
            &&& (g_next < active_g ==> eg_next_before.link_handoff.is_some() && eg_next_before.link_word.is_some())
            &&& after_view.contains(prior.tail.hist().thread_view(born_ts))
            &&& after_view.contains(f_next.key.initial)
            &&& after_view.contains(f_next.owner.1@.initialized_at())
            &&& after_view.contains(lh.succ_stored_at)
            &&& after_view.contains(cs_va.thread_view())
        }),
{
    reveal(live_inv);
    let ghost eg_before = GenEntry::from_parts(prior.generations[g]);
    let ghost eg_next_before = GenEntry::from_parts(prior.generations[g_next]);
    let ghost f_next = eg_next_before.fixed@;
    let ghost born_ts = f_next.born_tail_stamp;
    let ghost lh = FrozenLinkHandoff::from_parts(eg_before.link_handoff.unwrap());
    let ghost cs_va = eg_next_before.consumer_start.unwrap();
    assert(INCREMENT == 2) by (compute);
    assert(gen_entry_valid(key, prior, g) && gen_entry_valid(key, prior, g_next));
    reveal(gen_entry_valid_fields);
    let ghost full_old = Life::from_parts(eg_before.life.unwrap()).with_link_word(eg_before.link_point@);
    assert(full_old.valid());
    reveal(gen_intervals_valid);
    assert(gen_intervals_valid(prior.generations));
    if prior.staged_next.is_some() {
        let sn = StagedNext::from_parts(prior.staged_next.unwrap());
        assert(prior.ledger@.generation_at(prior.tails@.tip()) < sn.generation);
        assert(g < sn.generation && g_next < sn.generation);
    }
    prior.tails@.positions_cover(prior.tail);
    tail_views_monotone_at(prior.tails@, prior.tail, born_ts, loaded_ts);
    ThreadView::contains_trans(after_view, prior.tail.hist().thread_view(loaded_ts), prior.tail.hist().thread_view(born_ts));
    ThreadView::contains_trans(after_view, prior.tail.hist().thread_view(born_ts), f_next.key.initial);
    ThreadView::contains_trans(after_view, prior.tail.hist().thread_view(born_ts), f_next.owner.1@.initialized_at());
    ThreadView::contains_trans(after_view, prior.tail.hist().thread_view(born_ts), lh.publication@.receipt().message_view);
    ThreadView::contains_trans(after_view, lh.publication@.receipt().message_view, lh.succ_stored_at);
    ThreadView::contains_trans(after_view, prior.tail.hist().thread_view(born_ts), cs_va.thread_view());
}

#[verifier::spinoff_prover]
proof fn commit_cross_link_gen_entries_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    old_life: LiveSlots<T, S>,
    retired: RetiredLife,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(g),
        prior.generations.contains_key(g_next),
        g == prior.consumer_auth@.gen_stamp,
        g < g_next <= prior.ledger@.generation_at(prior.tails@.tip()),
        state.consumer_auth@.gen_stamp == g_next,
        state.consumer_auth@.gen_consumed == fr,
        state.tail == prior.tail,
        state.tails == prior.tails,
        state.epoch == prior.epoch,
        state.epochs == prior.epochs,
        state.head == prior.head,
        state.ledger == prior.ledger,
        state.staged_next == prior.staged_next,
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life
            &&& e_old_b.retired.is_none()
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.instance == e_old_b.instance
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired
            &&& e_old_a.link_point == e_old_b.link_point
            &&& e_old_a.link_word.is_none()
            &&& e_old_a.successor == e_old_b.successor
            &&& e_old_a.consumer_start == e_old_b.consumer_start
            &&& e_old_a.link_handoff.is_none()
            &&& e_old_b.fixed@.key.first < fr
            &&& old_life.frozen == Some(fr)
            &&& old_life.end == fr + 1
            &&& retired.valid(old_life.key.registry, old_life.key.first)
            &&& retired.frozen == fr
            &&& retired.marks == old_life.marks
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& e_next_a.fixed == e_next_b.fixed
            &&& e_next_a.instance == e_next_b.instance
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
            &&& e_old_b.link_handoff.is_some()
            &&& FrozenLinkHandoff::from_parts(e_old_b.link_handoff.unwrap()).next_gen == g_next
        }),
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        if gx != g_next && gx != g {
            assert(prior.generations.contains_key(gx));
            assert(state.generations[gx] == prior.generations[gx]);
            assert(gen_entry_valid(key, prior, gx));
            if g < gx && gx < g_next {
                reveal(gen_intervals_valid);
                assert(gen_intervals_valid(prior.generations));
                assert(g_next <= gx);
                assert(false);
            }
        } else if gx == g {
            assert(gen_entry_valid(key, prior, g));
            assert(!(state.consumer_auth@.gen_stamp <= g));
            assert(g < state.consumer_auth@.gen_stamp);
        } else {
            assert(gen_entry_valid(key, prior, g_next));
        }
    };
}

#[verifier::spinoff_prover]
proof fn commit_cross_link_reestablish_inv<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    old_life_snap: LiveSlots<T, S>,
    retired_snap: RetiredLife,
    born_ts: nat,
    after_view: ThreadView,
    vacated_next: Map<usize, crate::queues::verus::growing_physical::life::Vacated>,
)
    requires
        live_inv(key, prior),
        key.observer.is_none() || key.cursor_only,
        !key.words.bounded(),
        g == prior.consumer_auth@.gen_stamp,
        fr == prior.consumer_auth@.gen_consumed,
        prior.generations.contains_key(g),
        prior.generations.contains_key(g_next),
        g < g_next <= prior.ledger@.generation_at(prior.tails@.tip()),
        state == (LiveState {
            generations: state.generations,
            gen_log: state.gen_log,
            consumer_auth: state.consumer_auth,
            ..prior
        }),
        observations::gen_recorded(
            state.gen_log, key.gen_log, all_gen_fixed_map(state.generations, state.staged_next),
        ),
        state.consumer_auth.id() == prior.consumer_auth.id(),
        state.consumer_auth@ == (ConsumerHeadState {
            gen_stamp: g_next,
            gen_consumed: fr,
            gen_vacated: vacated_next,
            gen_cover_stamp: born_ts,
            gen_cover_view: after_view,
            ..prior.consumer_auth@
        }),
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let active_g = prior.ledger@.generation_at(prior.tails@.tip());
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            let f_next = e_next_b.fixed@;
            &&& born_ts == f_next.born_tail_stamp
            &&& f_next.key.first == fr
            &&& prior.tails@.positions().contains_key(born_ts)
            &&& prior.tails@.positions()[born_ts] == 2 * f_next.key.first + INCREMENT
            &&& prior.tail.hist().value(born_ts) & RESIZING == 0
            &&& super::head_cover::view_covers_tail(
                state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                after_view, born_ts,
            )
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life_snap
            &&& e_old_b.retired.is_none()
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.instance == e_old_b.instance
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired_snap
            &&& e_old_a.link_point == e_old_b.link_point
            &&& e_old_a.link_word.is_none()
            &&& e_old_a.successor == e_old_b.successor
            &&& e_old_a.consumer_start == e_old_b.consumer_start
            &&& e_old_a.link_handoff.is_none()
            &&& e_old_b.fixed@.key.first < fr
            &&& old_life_snap.frozen == Some(fr)
            &&& old_life_snap.end == fr + 1
            &&& old_life_snap.loaned_word.is_none()
            &&& retired_snap.valid(old_life_snap.key.registry, old_life_snap.key.first)
            &&& retired_snap.frozen == fr
            &&& retired_snap.marks == old_life_snap.marks
            &&& e_old_b.link_handoff.is_some()
            &&& FrozenLinkHandoff::from_parts(e_old_b.link_handoff.unwrap()).next_gen == g_next
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& Life::from_parts(e_next_a.life.unwrap()).consumed == fr
            &&& Life::from_parts(e_next_a.life.unwrap()).vacated == vacated_next
            &&& e_next_a.fixed == e_next_b.fixed
            &&& e_next_a.instance == e_next_b.instance
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
            &&& (g_next < active_g ==> e_next_b.link_handoff.is_some() && e_next_b.link_word.is_some())
        }),
    ensures
        live_inv(key, state),
{
    commit_cross_link_gen_entries_valid(key, prior, state, g, g_next, fr, old_life_snap, retired_snap);
    commit_cross_link_intervals_and_pub(key, prior, state, g, g_next, fr, old_life_snap, retired_snap);
    reveal(live_inv);
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    assert(words_valid(key, state));
    assert(phase_valid(key, state)) by {
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        assert(g_next <= active_g);
        if state.phase_auth@.link_published.is_some() {
            let sg = state.phase_auth@.staged_gen.unwrap();
            assert(g_next <= active_g < sg);
        }
    };
    assert(consumer_valid(key, state)) by {
        reveal(gen_entry_valid_fields);
        reveal(gen_intervals_valid);
        assert(INCREMENT == 2) by (compute);
        assert(consumer_valid(key, prior));
        assert(gen_entry_valid(key, prior, g_next));
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        let f_next = GenEntry::from_parts(prior.generations[g_next]).fixed@;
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
    assert(active_gen_valid(key, state));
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
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
}

/// Commits crossing a frozen `LINK` generation boundary from `g` to `g_next` inside `mp_consume_slot_shared`,
/// retiring `g`'s frozen `Life`, installing `g_next`'s `ConsumerGenStart` into `cursor`, minting a
/// `LiveGenReceipt` for `g_next`, advancing `consumer_auth@` onto `g_next`, and returning `g`'s
/// successor word permission so the consumer can load the next chunk pointer.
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
            &&& eg.life matches Some(lp)
                && Life::from_parts(lp).frozen == Some(old(cursor).head_tok@.gen_consumed)
                && Life::from_parts(lp).loaned_word.is_none()
            &&& eg.link_handoff.is_some()
            &&& FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap()).next_gen == g_next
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
        final(cursor).head_tok@.gen_stamp == g_next,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed,
        g < final(cursor).head_tok@.gen_stamp,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).give == old(cursor).give,
        final(cursor).entry matches Some(er)
            && mp_entry_right_valid(er, final(cursor).gen_receipt.1@.1, key.words.head(), after_view@),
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
    let ghost prior = *state;
    assert(prior.consumer_auth.id() == key.consumer_id) by {
        reveal(live_inv);
    };
    state.consumer_auth.agree(&cursor.head_tok);
    commit_cross_link_pre_facts(key, prior, g, g_next, loaded_ts, after_view@);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    assert(cursor.gen_receipt.1@.1 == GenEntry::from_parts(prior.generations[g]).fixed@);
    let ghost prior_c = state.consumer_auth@;
    let ghost fr = prior_c.gen_consumed;
    let ghost eg_next_before = GenEntry::from_parts(prior.generations[g_next]);
    let ghost f_next = eg_next_before.fixed@;
    let ghost born_ts = f_next.born_tail_stamp;

    let tracked old_parts = state.generations.tracked_remove(g);
    let tracked mut old_entry = GenEntry::unpack(old_parts);
    let tracked lh_parts = old_entry.link_handoff.tracked_take();
    let tracked _old_lw = old_entry.link_word.tracked_take();
    let tracked old_life = Life::unpack(old_entry.life.tracked_take(), old_entry.instance.clone());
    let ghost old_life_snap = old_life;
    assert(old_life.valid_with_link(old_entry.link_point@));
    old_life.reader.agree(&cursor.reader);
    let tracked (_old_vac, _old_pts, _, retired) = old_life.retire_frozen_link(
        &cursor.reader, old_entry.link_point@.unwrap(),
    );
    let ghost retired_snap = retired;
    old_entry.life = None;
    old_entry.retired = Some(retired.pack());
    old_entry.link_handoff = None;
    old_entry.link_word = None;
    state.generations.tracked_insert(g, old_entry.pack());
    let tracked lh = FrozenLinkHandoff::unpack(lh_parts);
    lh.successor.get_timestamp_monotonic(after_view@, lh.succ_stored_at);
    let tracked succ_word = lh.successor;
    let ghost succ_stamp = lh.succ_stamp;

    let tracked next_parts = state.generations.tracked_remove(g_next);
    let tracked mut next_entry = GenEntry::unpack(next_parts);
    let tracked cs_va = next_entry.consumer_start.tracked_take();
    let tracked (share_next, reader_next, entry_next) = cs_va.into_inner(after_view);
    mp_entry_right_monotonic(entry_next, f_next, key.words.head(), cs_va.thread_view(), after_view@);
    let tracked life_next = Life::unpack(next_entry.life.tracked_take(), next_entry.instance.clone());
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
    next_entry.life = Some(life_next.pack());
    next_entry.consumer_start = None;
    state.generations.tracked_insert(g_next, next_entry.pack());

    assert(state.generations.dom() =~= prior.generations.dom());
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    let tracked gen_receipt_next = observations::register_gen(
        &mut state.gen_log, &state.gen_log_inst,
        all_gen_fixed_map(state.generations, state.staged_next), g_next, f_next,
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

    commit_cross_link_reestablish_inv(
        key, prior, *state, g, g_next, fr, old_life_snap, retired_snap,
        born_ts, after_view@, vacated_next,
    );
    (succ_word, Ghost(succ_stamp))
}

} // verus!
