// verus: proven
//! Shared multi-producer atomic operations under `LiveShared<T, S>`:
//! bounded full check, epoch renewal, freeze, epoch install, reopen with first slot, and head release.

use super::QueueWord;
#[cfg(verus_keep_ghost)]
use super::ReadPermit;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::Chunk;
use crate::queues::chunk::SlotStorage;
use crate::queues::queue_utils::RESIZING;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::coherence::coherent_epoch_bounds;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::custody::ChunkGenerations;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id, obs_floor,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::head_cover::{
    record_live_renewal, view_covers_tail, view_covers_tail_seen,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live::{
    ConsumerHeadState, ConsumerHeadTok, CycleFloorTok, CycleObserver, EpochRead, FreezeCustody,
    GenEntry, GenFixed, HeadRead, LiveBatch, LiveSample, LiveShared, LiveState, LiveWitness,
    ResizePhase, ResizePhaseTok, authenticate_observer, gen_entry_valid, gen_entry_valid_fields,
    gen_frozen, gen_intervals_valid, live_inv, live_mp_inv_iff, observer_period_bounds,
    open_live_words, pub_valid, register_epoch_read, register_tail_read, witness_id,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live_transitions::{
    commit_finish, commit_freeze, commit_head_release, commit_install, commit_renew,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, PubReceipt, TailRead};
#[cfg(verus_keep_ghost)]
use super::super::verus::{
    HeadRight, MpEpochHistory, MpTailHistory, ResizeClaim, TicketEvidence, TicketObservation,
    resize_fields, ticket_observation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core_config::Config;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::SideRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::remaining;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    TICKET_PERIOD, exact_wrapping_credit, published_latest, represents, sees_latest,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::{
    bounded_full_distance, same_position_before_recurrence, unsigned_ticket_distance,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{StoreData, UpdateData, group_view_history, update_fail};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

verus! {
broadcast use {
    group_view_history, group_thread_view_axioms, ticket_observation, resize_fields, live_mp_inv_iff,
};
}

impl QueueWord {
    /// Converts the caller's observed distance bounds into an exact refusal.
    #[inline(always)]
    #[verus_verify]
    #[verus_spec(full =>
        with Ghost(tail_ticket): Ghost<i64>, Ghost(head_ticket): Ghost<i64>,
            Ghost(tail_pos): Ghost<int>, Ghost(head_pos): Ghost<int>,
            Tracked(limit): Tracked<super::shared_sample::RefusalLimit>
        requires
            0 < window < TICKET_PERIOD,
            represents(tail_ticket, tail_pos),
            represents(head_ticket, head_pos),
            used == unsigned_ticket_distance(tail_ticket, head_ticket),
            used >= window as u64,
            tail_pos <= head_pos + window,
            limit.bound_to(used, window),
            limit.within_cycle() ==> head_pos - tail_pos < TICKET_PERIOD - window,
        ensures
            full == (used == window as u64),
            full ==> tail_pos - head_pos == window,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_bounded_full_shared(&self, used: u64, window: i64) -> bool {
        let full =
            verus_exec_expr! { super::counter_limits::observed_full(used, window, Tracked(limit)) };
        proof! {
            if full {
                bounded_full_distance(tail_ticket, head_ticket, window, tail_pos, head_pos);
            }
        }
        full
    }

    /// Renews the shared epoch under `LiveShared<T, S>` (spends 0 cycle budget).
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<&LiveSample<T, S>>,
            Tracked(head_read): Tracked<&HeadRead>,
            Tracked(epoch_load): Tracked<ReadPermit<TailRead, TicketObservation>>, Tracked(head_load): Tracked<ReadPermit<TailRead, TicketObservation>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> renewed: (Tracked<Option<EpochRead>>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.epoch(),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(*sample, *obs, old(view)@),
            shared.constant().head_read_ok(*head_read, *obs),
            epoch_load.matches_read(sample.epoch, sample.epoch.1@.0.observation()), epoch_load.follows(sample.tail),
            head_load.matches_read(*head_read, head_read.1@.0.observation()), head_load.follows(sample.epoch),
            head_read.1@.0.observation().seen.contains(sample.epoch.1@.0.observation().seen),
            old(view)@.contains(head_read.1@.0.observation().seen),
            current == sample.epoch.1@.0.observation().ticket == sample.tail.1@.0.observation().ticket,
            head == head_read.1@.0.observation().ticket,
            window == shared.constant().words.window(),
            shared.constant().words.bounded() ==> sample.epoch.1@.1 <= head_read.1@.1 + window,
            unsigned_ticket_distance(current, head) < window as u64,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            result.0 == wrapping_add(head, window),
            renewed.0@.is_some() == result.1.is_ok(),
            match result.1 {
                Ok(_) => {
                    let er = renewed.0@.unwrap();
                    &&& shared.constant().epoch_read_ok(er, *obs)
                    &&& er.1@.0.observation().ticket == result.0
                    &&& er.1@.0.observation().seen == final(view)@
                    &&& er.1@.1 == head_read.1@.1 + window
                    &&& sample.tail.1@.1 < er.1@.1
                    &&& result.0 != current
                    &&& old(witness).is_some() ==> {
                        let old_snap = old(witness).unwrap()@;
                        let new_snap = final(witness).unwrap()@;
                        &&& new_snap.tails == old_snap.tails && new_snap.tail == old_snap.tail
                        &&& new_snap.head == old_snap.head
                        &&& new_snap.epochs.positions() == old_snap.epochs.positions().insert(
                            renewed.1@.load_timestamp + 1, head_read.1@.1 + window,
                        )
                        &&& (sees_latest(old_snap.epoch, old(view)@, old_snap.epochs.tip()) ==> {
                            &&& renewed.1@.load_timestamp == old_snap.epochs.tip()
                            &&& new_snap.epochs.tip() == renewed.1@.load_timestamp + 1
                            &&& new_snap.epoch.hist().is_max_timestamp(new_snap.epochs.tip())
                            &&& sees_latest(new_snap.epoch, final(view)@, new_snap.epochs.tip())
                        })
                    }
                },
                Err(_) => {
                    &&& *final(witness) == *old(witness)
                    &&& old(witness).is_some() ==> exists |other: i64| other != current &&
                        #[trigger] update_fail(
                            old(witness).unwrap()@.epoch, final(witness).unwrap()@.epoch,
                            old(view)@, final(view)@, other, Ordering::Relaxed, renewed.1@,
                        )
                },
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_renew_shared<T, S: SlotStorage<T>>(
        &self,
        current: i64,
        head: i64,
        window: i64,
    ) -> (i64, Result<i64, i64>) {
        let next = head.wrapping_add(window);
        let next_pair;
        proof_decl! { let tracked epoch_receipt; let ghost event; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let ghost head_right = HeadRight::from_parts(state.head);
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
                    observations::authenticate_word(
                        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch,
                        state.epoch, state.epochs@.positions(), before,
                    );
                    observations::authenticate_word(
                        &state.head_reads, &state.head_reads_inst, head_read,
                        head_right.word(), head_right.positions(), before,
                    );
                    if 0 <= state.cycle_floor.value() {
                        observer_period_bounds(key, &state, obs, sample.epoch.1@.0.observation().stamp);
                        observer_period_bounds(key, &state, obs, head_read.1@.0.observation().stamp);
                    }
                }
                let tracked limit = super::shared_sample::ReservationLimit::renewal(
                    key, &state, sample, head_read, *obs, before, epoch_load, head_load,
                );
                let tracked mut epoch = state.epoch;
                let tracked mut epochs = MpEpochHistory::with_epoch(state.epochs, &epoch);
                let (res, Ghost(up)) = super::counter_limits::compare_in_window(
                    self, current, next, Tracked(&mut *view), Tracked(&mut epoch), Tracked(limit),
                );
                next_pair = (next, res);
                proof {
                    state.epoch = epoch;
                    event = up;
                    exact_wrapping_credit(head, head, window, head_read.1@.1, head_read.1@.1);
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    match res {
                        Ok(_) => {
                            assert(prior_state.epoch.hist().get_value(up.load_timestamp) == Some(current));
                            prior_state.epochs@.positions_cover(prior_state.epoch);
                            let pos = prior_state.epochs@.positions()[up.load_timestamp];
                            if 0 <= prior_state.cycle_floor.value() {
                                let tip = prior_state.epochs@.tip();
                                assert(up.load_timestamp <= tip);
                                if up.load_timestamp < tip {
                                    assert(pos <= prior_state.epochs@.positions()[tip]);
                                }
                            }
                            record_live_renewal(
                                &mut epochs, prior_state.tails@, prior_state.tail, prior_state.epoch,
                                state.epoch, head_right, window, sample.epoch.1@.0, head_read.1@.0,
                                before, next, up,
                            );
                            if witness.is_some()
                                && sees_latest(prior_state.epoch, before, prior_state.epochs@.tip())
                            {
                                assert(up.load_timestamp == prior_state.epochs@.tip());
                                assert(epochs.tip() == up.load_timestamp + 1);
                                assert(state.epoch.hist().is_max_timestamp(up.load_timestamp + 1));
                                assert(sees_latest(state.epoch, view@, up.load_timestamp + 1));
                            }
                            let ghost ev = TicketEvidence { observation: TicketObservation {
                                word: self.loc(), ticket: next, stamp: up.load_timestamp + 1,
                                message: up.store_message_view, seen: view@,
                            } };
                            assert(ev.observation() == ev.observation);
                            commit_renew(
                                key, prior_state, &mut state, epochs, head_read, witness,
                                before, view@, current, next, up,
                            );
                            if witness.is_some()
                                && sees_latest(prior_state.epoch, before, prior_state.epochs@.tip())
                            {
                                assert(witness.unwrap()@.epochs.tip() == up.load_timestamp + 1);
                                assert(witness.unwrap()@.epoch.hist().is_max_timestamp(up.load_timestamp + 1));
                                assert(sees_latest(witness.unwrap()@.epoch, view@, up.load_timestamp + 1));
                            }
                            assert(sample.epoch.1@.1 < head_read.1@.1 + window);
                            assert(state.epoch.hist().get(up.load_timestamp + 1) == Some((next, up.store_message_view)));
                            assert(ev.recorded(state.epoch, view@));
                            let tracked er = register_epoch_read(key, &mut state, ev);
                            epoch_receipt = Some(er);
                        },
                        Err(other) => {
                            if witness.is_some() {
                                assert(other != current && update_fail(
                                    witness.unwrap()@.epoch, witness.unwrap()@.epoch, before, view@, other, Ordering::Relaxed, up,
                                ));
                            }
                            epoch_receipt = None;
                        },
                    }
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(epoch_receipt), Ghost(event)) }
        next_pair
    }

    /// Freezes the shared tail under `LiveShared<T, S>` (spends 1 cycle budget unit on Ok)
    /// and hands out exclusive resize custody.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Tracked(head_read): Tracked<HeadRead>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(call_start_view): Ghost<ThreadView>,
            Ghost(config): Ghost<Config>
            -> frozen: (Tracked<Option<FreezeCustody<T, S>>>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.tail(),
            !shared.constant().words.bounded(),
            config.valid_credit_window(), !config.bounded_mode(),
            config.credit_window() == shared.constant().words.window(),
            shared.constant().observer == witness_id(*old(witness)),
            old(view)@.contains(call_start_view),
            call_start_view.contains(shared.constant().base),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            shared.constant().head_read_ok(head_read, *obs),
            old(view)@.contains(head_read.1@.0.observation().seen),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= RESIZING as nat,
            current == sample.tail.1@.0.observation().ticket == sample.epoch.1@.0.observation().ticket,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            frozen.0@.is_some() == result.is_ok(),
            match result {
                Ok(prev) => {
                    let custody = frozen.0@.unwrap();
                    let meta = custody.old_meta;
                    let slots = meta.owner.1@.chunk_value().slot_values();
                    let link_slot = meta.key.index(sample.tail.1@.1 / 2);
                    &&& prev == current
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - RESIZING as nat
                    &&& custody.claim.sample().tail == self.loc()
                    &&& custody.claim.sample().epoch == shared.constant().words.epoch()
                    &&& custody.claim.sample().ticket == current
                    &&& custody.claim.sample().logical_tail == sample.tail.1@.1
                    &&& custody.claim.sample().window == shared.constant().words.window()
                    &&& custody.claim.head() == shared.constant().words.head()
                    &&& custody.claim.installed().is_none() && custody.claim.linked().is_none()
                    &&& final(view)@.contains(custody.claim.freeze().store_message_view)
                    &&& custody.phase.id() == shared.constant().phase_id
                    &&& custody.phase@.frozen_at == Some(sample.tail.1@.1)
                    &&& custody.phase@.freeze_stamp == Some(custody.claim.freeze().load_timestamp + 1)
                    &&& custody.phase@.freeze_ticket == Some(current)
                    &&& custody.phase@.freeze_view == Some(custody.claim.freeze().store_message_view)
                    &&& custody.phase@.freeze_epoch_stamp == Some(custody.claim.sample().epoch_stamp)
                    &&& custody.phase@.freeze_link_point == Some(custody.link_point@)
                    &&& custody.phase@.freeze_successor_loc == Some(custody.claim.sample().successor_cell)
                    &&& custody.phase@.freeze_meta == Some(meta)
                    &&& custody.phase@.installed_epoch.is_none()
                    &&& custody.phase@.staged_gen.is_none()
                    &&& custody.phase@.staged_lease.is_none()
                    &&& custody.phase@.staged_view.is_none()
                    &&& custody.phase@.staged_meta.is_none()
                    &&& custody.phase@.link_published.is_none()
                    &&& custody.head_read == head_read
                    &&& observations::start_bound_issued(custody.start_bound, shared.constant().start_bounds)
                    &&& custody.start_bound.1@ == (call_start_view, custody.claim.freeze().load_timestamp, sample.tail.1@.1)
                    &&& meta.pointer == sample.chunk.1@.1
                    &&& meta.owner.0 == Some(meta.owner.1@)
                    &&& meta.owner.1@.binds(meta.pointer)
                    &&& slots.len() == shared.constant().slots
                    &&& meta.key.slots() == shared.constant().slots
                    &&& final(view)@.contains(meta.owner.1@.initialized_at())
                    &&& custody.take.id() == shared.constant().take_id.unwrap() && !custody.take@.pending
                    &&& final(view)@.contains(custody.take@.view)
                    &&& custody.share.valid(meta.share_id, remaining((link_slot + 1) as nat))
                    &&& custody.share.resource() == meta.owner
                    &&& custody.link_right.position == sample.tail.1@.1 / 2
                    &&& S::link_cell_vacant(slots, link_slot, custody.cell)
                    &&& custody.successor.loc() == meta.owner.1@.chunk_value().successor_location()
                    &&& custody.successor.loc() == custody.claim.sample().successor_cell
                    &&& custody.successor.hist().is_max_timestamp(custody.successor_empty)
                    &&& custody.successor.hist().get_value(custody.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
                    &&& sees_latest(custody.successor, final(view)@, custody.successor_empty)
                    &&& custody.link_point@.loc() == custody.claim.sample().link_slot
                    &&& custody.link_point@.loc() == slots[link_slot as int].link_location()
                    &&& custody.link_point@.hist().get_value(custody.vacant_stamp) == Some(S::link_vacancy())
                    &&& sees_latest(custody.link_point@, final(view)@, custody.vacant_stamp)
                    &&& final(view)@.contains(custody.link_point@.hist().thread_view(custody.vacant_stamp))
                },
                Err(other) => {
                    &&& other != current
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                    &&& *final(witness) == *old(witness)
                    &&& old(witness).is_some() ==> update_fail(
                        old(witness).unwrap()@.tail, final(witness).unwrap()@.tail,
                        old(view)@, final(view)@, other, Ordering::Relaxed, frozen.1@,
                    )
                },
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_freeze_shared<T, S: SlotStorage<T>>(
        &self,
        current: i64,
    ) -> Result<i64, i64> {
        let frozen_val = current | RESIZING;
        let result;
        proof_decl! {
            let tracked out_custody;
            let ghost event;
            let tracked mut sample = sample;
            let tracked tail_load = sample.tail_load.tracked_take();
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let ghost tail_stamp = sample.tail.1@.0.observation().stamp;
                let ghost epoch_stamp = sample.epoch.1@.0.observation().stamp;
                let ghost l = sample.tail.1@.1;
                proof { assert(tail_load.matches_read(sample.tail, sample.tail.1@.0.observation())); }
                let ghost rsample = state.ledger@.resize_sample(
                    key.words.epoch(), tail_stamp, epoch_stamp, current, l, key.words.window(),
                );
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
                    observations::authenticate_word(
                        &state.tail_reads, &state.tail_reads_inst, &sample.tail,
                        state.tail, state.tails@.positions(), before,
                    );
                    observations::authenticate_word(
                        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch,
                        state.epoch, state.epochs@.positions(), before,
                    );
                    if 0 <= state.cycle_floor.value() {
                        observer_period_bounds(key, &state, obs, tail_stamp);
                        assert(state.tails@.before_recurrence(tail_stamp));
                    }
                }
                let tracked limit = super::shared_sample::ReservationLimit::tail(
                    key, &state, &sample, *obs, before, tail_load,
                );
                let tracked mut tail = state.tail;
                let tracked mut progress = MpTailHistory::with_tail(state.tails, &tail);
                let (res, Ghost(up)) = super::counter_limits::compare_in_window(
                    self, current, frozen_val, Tracked(&mut *view), Tracked(&mut tail), Tracked(limit),
                );
                result = res;
                proof {
                    state.tail = tail;
                    event = up;
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    if res.is_ok() {
                        assert(prior_state.tail.hist().get_value(up.load_timestamp) == Some(current));
                        assert(prior_state.tail.hist().contains_timestamp(up.load_timestamp));
                        progress.update_is_current(prior_state.tail, state.tail, frozen_val, up);
                        progress.match_tail_read(prior_state.tail, sample.tail.1@.0, before, up.load_timestamp);
                        assert(tail_stamp == up.load_timestamp);
                        coherent_epoch_bounds(
                            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
                            key.words.window() as int, epoch_stamp,
                        );
                        same_position_before_recurrence(current, l, sample.epoch.1@.1);
                        assert(RESIZING == 1) by (compute);
                        assert(current <= i64::MAX - 1 && (current | 1) == current + 1) by (bit_vector)
                            requires current & 1 == 0;
                        exact_wrapping_credit(current, current, RESIZING, l, l);
                        assert(wrapping_add(current, RESIZING) == frozen_val);
                        progress.append(prior_state.tail, state.tail, frozen_val, up, l + RESIZING);
                        let tracked prior_ledger = ChunkGenerations::unpack_ledger(state.ledger);
                        prior_ledger.sample_names_generation(
                            prior_state.chunk_pt(key), prior_state.tail, key.words.epoch(),
                            tail_stamp, epoch_stamp, current, l, key.words.window(),
                        );
                        let tracked claim = ResizeClaim::begin(key.words, rsample, up);
                        let tracked custody = commit_freeze(
                            key, prior_state, &mut state, progress, claim, budget,
                            sample, head_read, obs, witness, *view, call_start_view, before, current, up,
                        );
                        out_custody = Some(custody);
                    } else {
                        out_custody = None;
                    }
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(out_custody), Ghost(event)) }
        result
    }

    /// Installs the next generation's epoch credit under `LiveShared<T, S>`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(claim): Tracked<&mut ResizeClaim>,
            Tracked(phase_tok): Tracked<&mut ResizePhaseTok<T, S>>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires
            self.loc() == shared.constant().words.epoch(),
            !shared.constant().words.bounded(),
            shared.constant().observer == witness_id(*old(witness)),
            old(claim).sample().epoch == self.loc(),
            old(claim).sample().tail == shared.constant().words.tail(),
            old(claim).sample().ticket == ticket,
            old(claim).sample().window == window,
            window == shared.constant().words.window(),
            old(claim).installed().is_none(),
            old(claim).linked().is_none(),
            old(phase_tok).id() == shared.constant().phase_id,
            old(phase_tok)@.frozen_at == Some(old(claim).sample().logical_tail),
            old(phase_tok)@.freeze_stamp == Some(old(claim).freeze().load_timestamp + 1),
            old(phase_tok)@.freeze_ticket == Some(ticket),
            old(phase_tok)@.freeze_view == Some(old(claim).freeze().store_message_view),
            old(phase_tok)@.freeze_epoch_stamp == Some(old(claim).sample().epoch_stamp),
            old(phase_tok)@.installed_epoch.is_none(),
            old(view)@.contains(old(claim).freeze().store_message_view),
            old(view)@.contains(shared.constant().base),
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(claim).sample() == old(claim).sample(),
            final(claim).head() == old(claim).head(),
            final(claim).freeze() == old(claim).freeze(),
            final(claim).linked().is_none(),
            final(claim).installed() == Some((write@, final(view)@)),
            final(phase_tok).id() == shared.constant().phase_id,
            final(phase_tok)@ == (ResizePhase {
                installed_epoch: Some((write@.timestamp, final(view)@)),
                epoch_reuse_floor: old(claim).sample().logical_tail,
                ..old(phase_tok)@
            }),
            final(view)@.contains(old(view)@),
            write@.order == Ordering::Release,
            write@.message_view.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_install_shared<T, S: SlotStorage<T>>(
        &self,
        ticket: i64,
        window: i64,
    ) {
        let next_epoch = ticket.wrapping_add(window);
        proof_decl! { let ghost wrote; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let tracked mut epoch = state.epoch;
                let tracked mut epochs = MpEpochHistory::with_epoch(state.epochs, &epoch);
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    state.phase_auth.agree(phase_tok);
                    let freeze_stamp = claim.freeze().load_timestamp + 1;
                    let prev_tail_stamp = claim.freeze().load_timestamp;
                    assert(state.tails@.tip() == freeze_stamp);
                    assert(state.tail.get_timestamp(claim.freeze().store_message_view) matches Some(f) && freeze_stamp <= f);
                    state.tail.get_timestamp_monotonic(before, claim.freeze().store_message_view);
                    assert(claim.frozen(state.tail, before));
                    assert(epochs.sees_install(epoch, claim.freeze().store_message_view));
                    epoch.get_timestamp_monotonic(before, claim.freeze().store_message_view);
                    coherent_epoch_bounds(
                        state.tails@, state.tail, epochs, epoch, window as int, epochs.tip(),
                    );
                    assert(RESIZING == 1) by (compute);
                    assert(epochs.positions()[epochs.tip()] <= claim.sample().logical_tail + window);
                }
                let Ghost(w) = self.0.store(
                    next_epoch, Ordering::Release, Tracked(&mut *view), Tracked(&mut epoch),
                );
                proof {
                    wrote = w;
                    exact_wrapping_credit(
                        ticket, ticket, window,
                        claim.sample().logical_tail, claim.sample().logical_tail,
                    );
                    state.tail.get_timestamp_monotonic(view@, before);
                    epochs.record_install(
                        prior_state.epoch, epoch, before, view@, next_epoch, w,
                        claim.sample().logical_tail + window,
                    );
                    claim.installed = Some((w, view@));
                    state.epoch = epoch;
                    commit_install(
                        key, prior_state, &mut state, phase_tok, epochs, claim, witness,
                        next_epoch, w, view@,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Ghost(wrote) }
        ()
    }

    /// Reopens the frozen tail under `LiveShared<T, S>` (spends 1 cycle budget unit),
    /// promotes the staged new generation into `generations`, and returns
    /// the resizer's own 1-item `LiveBatch<T, S>`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(previous =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(claim): Tracked<ResizeClaim>,
            Tracked(phase_tok): Tracked<ResizePhaseTok<T, S>>,
            Tracked(take): Tracked<SideRight>,
            Ghost(meta_new): Ghost<GenFixed<T, S>>,
            Ghost(staged_gen): Ghost<nat>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<LiveBatch<T, S>>, Tracked<TailRead>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.tail(),
            !shared.constant().words.bounded(),
            shared.constant().observer == witness_id(*old(witness)),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= RESIZING as nat,
            claim.sample().tail == self.loc(),
            claim.installed().is_some(),
            claim.linked().is_some(),
            phase_tok.id() == shared.constant().phase_id,
            phase_tok@.frozen_at == Some(claim.sample().logical_tail),
            phase_tok@.freeze_stamp == Some(claim.freeze().load_timestamp + 1),
            phase_tok@.freeze_ticket == Some(claim.sample().ticket),
            phase_tok@.freeze_view == Some(claim.freeze().store_message_view),
            phase_tok@.installed_epoch == Some((claim.installed().unwrap().0.timestamp, claim.installed().unwrap().1)),
            phase_tok@.staged_gen == Some(staged_gen),
            phase_tok@.staged_lease == Some(meta_new.owner.1@),
            phase_tok@.staged_meta == Some(meta_new),
            phase_tok@.link_published == Some(claim.linked().unwrap().message_view),
            old(view)@.contains(claim.freeze().store_message_view),
            old(view)@.contains(claim.linked().unwrap().message_view),
            claim.linked().unwrap().message_view.contains(claim.installed().unwrap().1),
            claim.sample().ticket & RESIZING == 0,
            represents(claim.sample().ticket, claim.sample().logical_tail),
            take.id() == shared.constant().take_id.unwrap() && !take@.pending,
            old(view)@.contains(take@.view),
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(view)@.contains(old(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            budget_count(*final(budget)) == budget_count(*old(budget)) - RESIZING as nat,
            previous == claim.sample().ticket | RESIZING,
            out.0@.1@ == staged_gen,
            out.0@.2@ == meta_new,
            shared.constant().batch_ok(out.0@, meta_new.pointer, claim.sample().logical_tail, INCREMENT as int, final(view)@),
            observations::issued(out.1@, shared.constant().tail_reads),
            out.1@.1@.0.observation().seen == final(view)@,
            out.1@.1@.1 == claim.sample().logical_tail + RESIZING,
            observations::reopened(out.1@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_finish_shared<T, S: SlotStorage<T>>(&self) -> i64 {
        let prev;
        proof_decl! { let tracked batch; let tracked end_read; let ghost event; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let tracked mut tail = state.tail;
                let tracked mut progress = MpTailHistory::with_tail(state.tails, &tail);
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    state.phase_auth.agree(&phase_tok);
                    let freeze_stamp = claim.freeze().load_timestamp + 1;
                    assert(state.tails@.tip() == freeze_stamp);
                    assert(tail.get_timestamp(claim.freeze().store_message_view) matches Some(f) && freeze_stamp <= f);
                    tail.get_timestamp_monotonic(before, claim.freeze().store_message_view);
                    assert(claim.frozen(tail, before));
                }
                let (p, Ghost(up)) = self.0.fetch_add_wrapping(
                    RESIZING, Ordering::Release, Tracked(&mut *view), Tracked(&mut tail),
                );
                prev = p;
                proof {
                    assert(prior_state.tail.hist().contains_timestamp(up.load_timestamp));
                    let ticket = claim.sample().ticket;
                    assert(RESIZING == 1) by (compute);
                    assert(INCREMENT == 2) by (compute);
                    assert(ticket <= i64::MAX - 1 && (ticket | 1) == ticket + 1) by (bit_vector)
                        requires ticket & 1 == 0;
                    let next = wrapping_add(ticket, 2);
                    if ticket == i64::MAX - 1 {
                        assert(next == i64::MIN);
                        assert(next & 1 == 0) by (bit_vector) requires next == i64::MIN;
                    } else {
                        assert(next == ticket + 2);
                        assert(next & 1 == 0) by (bit_vector) requires next == ticket + 2, ticket & 1 == 0;
                    }
                    assert(wrapping_add(p, 1) == wrapping_add(ticket, 2));
                    exact_wrapping_credit(
                        ticket, ticket, INCREMENT,
                        claim.sample().logical_tail, claim.sample().logical_tail,
                    );
                    published_latest(
                        prior_state.tail, tail, before, view@, wrapping_add(p, RESIZING), up.load_timestamp,
                        StoreData {
                            order: Ordering::Release,
                            timestamp: up.load_timestamp + 1,
                            message_view: up.store_message_view,
                        },
                    );
                    progress.update_is_current(prior_state.tail, tail, wrapping_add(p, RESIZING), up);
                    progress.append(
                        prior_state.tail, tail, wrapping_add(p, RESIZING), up,
                        claim.sample().logical_tail + INCREMENT,
                    );
                    state.tail = tail;
                    event = up;
                    ThreadView::contains_trans(before, claim.linked().unwrap().message_view, claim.installed().unwrap().1);
                    let tracked (b, er) = commit_finish(
                        key, prior_state, &mut state, phase_tok, progress, budget, claim, take,
                        meta_new, witness, *view, before, p, up,
                    );
                    batch = b;
                    end_read = er;
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(batch), Tracked(end_read), Ghost(event)) }
        prev
    }

    /// Publishes the consumer head under `LiveShared<T, S>` using the consumer's internal
    /// covering tail stamp, returning an authenticated `HeadRead`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(consumer_tok): Tracked<&mut ConsumerHeadTok>,
            Ghost(pos): Ghost<int>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<HeadRead>, Ghost<StoreData>)
        requires
            self.loc() == shared.constant().words.head(),
            shared.constant().observer == witness_id(*old(witness)),
            old(consumer_tok).id() == shared.constant().consumer_id,
            old(consumer_tok)@.head_pos <= pos <= 2 * old(consumer_tok)@.gen_consumed,
            old(view)@.contains(old(consumer_tok)@.head_view),
            old(view)@.contains(old(consumer_tok)@.gen_cover_view),
            forall |i: usize| i < shared.constant().slots
                && #[trigger] old(consumer_tok)@.gen_vacated.contains_key(i)
                && 2 * old(consumer_tok)@.gen_vacated[i].ticket < pos
                ==> old(view)@.contains(old(consumer_tok)@.gen_vacated[i].seen),
            represents(value, pos), pos % 2 == 0,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(consumer_tok).id() == shared.constant().consumer_id,
            final(consumer_tok)@ == (ConsumerHeadState {
                head_tip: out.1@.timestamp, head_pos: pos, head_view: final(view)@, ..old(consumer_tok)@
            }),
            observations::issued(out.0@, shared.constant().head_reads),
            out.0@.1@.0.observation().word == self.loc(),
            out.0@.1@.0.observation().ticket == value,
            out.0@.1@.0.observation().stamp == out.1@.timestamp,
            out.0@.1@.0.observation().message == out.1@.message_view,
            out.0@.1@.0.observation().seen == final(view)@,
            out.0@.1@.1 == pos,
            final(view)@.contains(old(view)@),
            final(view)@.contains(out.1@.message_view),
            out.1@.order == Ordering::Release,
            old(witness).is_some() ==> {
                &&& final(witness).unwrap()@.tails == old(witness).unwrap()@.tails
                &&& final(witness).unwrap()@.tail == old(witness).unwrap()@.tail
                &&& final(witness).unwrap()@.epochs == old(witness).unwrap()@.epochs
                &&& final(witness).unwrap()@.epoch == old(witness).unwrap()@.epoch
                &&& final(witness).unwrap()@.head.positions().contains_key(final(witness).unwrap()@.head.tip())
                &&& final(witness).unwrap()@.head.positions()[final(witness).unwrap()@.head.tip()] == pos
                &&& sees_latest(final(witness).unwrap()@.head.word(), final(view)@, final(witness).unwrap()@.head.tip())
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "called by checked multi-producer head-release proofs"
    )]
    pub(in crate::queues) fn mp_publish_head_shared<T, S: SlotStorage<T>>(&self, value: i64) {
        proof_decl! { let tracked head_read; let ghost wrote; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let tracked mut head_right = HeadRight::unpack(state.head);
                let ghost prior_head = head_right;
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    state.consumer_auth.agree(consumer_tok);
                    head_right.word().get_timestamp_monotonic(before, consumer_tok@.head_view);
                    head_right.expose_word();
                }
                let Ghost(w) = self.0.store(value, Ordering::Release, Tracked(&mut *view), Tracked(&mut head_right.point));
                proof {
                    wrote = w;
                    head_right.expose_word();
                    head_right.record_head_release(prior_head, value, pos, before, view@, w);
                    state.head = head_right.pack();
                    head_read = commit_head_release(
                        key, prior_state, &mut state, consumer_tok,
                        value, pos, before, view@, w, witness,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(head_read), Ghost(wrote)) }
        ()
    }

    /// Reads the consumer's own published head ticket inside `LiveShared<T, S>`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "exercised by Verus live-MP unit proofs"
    )]
    #[verus_spec(ticket =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(consumer_tok): Tracked<&ConsumerHeadTok>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.loc() == shared.constant().words.head(),
            consumer_tok.id() == shared.constant().consumer_id,
            old(view)@.contains(consumer_tok@.head_view),
        ensures
            final(view)@.contains(old(view)@),
            represents(ticket, consumer_tok@.head_pos),
            ticket & RESIZING == 0,
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_own_head<T, S: SlotStorage<T>>(&self) -> i64 {
        let ticket;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    state.consumer_auth.agree(consumer_tok);
                    HeadRight::original_word(state.head);
                    let ghost head_right = HeadRight::from_parts(state.head);
                    head_right.word().get_timestamp_monotonic(before, consumer_tok@.head_view);
                }
                let (val, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&state.head.0));
                ticket = val;
                proof {
                    let ghost head_right = HeadRight::from_parts(state.head);
                    assert(read.timestamp == head_right.tip());
                    assert(head_right.positions().contains_key(read.timestamp));
                    assert(head_right.positions()[read.timestamp] == consumer_tok@.head_pos);
                    assert(represents(ticket, consumer_tok@.head_pos));
                    assert(consumer_tok@.head_pos % 2 == 0);
                    assert(RESIZING == 1) by (compute);
                    assert(ticket & 1i64 == 0) by {
                        assert(crate::queues::verus::sp_credit::TICKET_PERIOD % 2 == 0) by (compute);
                        assert((ticket as int - consumer_tok@.head_pos) % crate::queues::verus::sp_credit::TICKET_PERIOD == 0);
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
                            ticket as int - consumer_tok@.head_pos,
                            crate::queues::verus::sp_credit::TICKET_PERIOD,
                        );
                        assert(ticket % 2 == 0);
                        assert(ticket & 1i64 == 0) by (bit_vector) requires ticket % 2 == 0;
                    };
                    parts = state.pack();
                }
            });
        }};
        ticket
    }

    /// Acquire-loads `tail` inside `LiveShared<T, S>` for the consumer at `pos_ticket`.
    /// Returns `true` and an authenticated `TailRead` when `tail` is past `pos_ticket` and
    /// `pos_ticket | RESIZING`.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the shared invariant tracks slot storage only in proof mode"
    )]
    #[verus_spec(ready =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(consumer_tok): Tracked<&ConsumerHeadTok>,
            Tracked(pub_hint): Tracked<Option<(&PubReceipt<T>, &CycleObserver, &CycleFloorTok)>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: Tracked<Option<TailRead>>
        requires
            self.loc() == shared.constant().words.tail(),
            consumer_tok.id() == shared.constant().consumer_id,
            represents(pos_ticket, 2 * consumer_tok@.gen_consumed),
            pos_ticket & RESIZING == 0,
            old(view)@.contains(shared.constant().base),
            old(view)@.contains(consumer_tok@.gen_cover_view),
            pub_hint matches Some((pr, obs, floor)) ==> {
                &&& floor.id() == shared.constant().cycle_floor_id
                &&& 0 <= floor@
                &&& observations::pub_issued(*pr, shared.constant().pub_log)
                &&& pr.1@.0 == consumer_tok@.gen_consumed
                &&& old(view)@.contains(pr.1@.4)
                &&& shared.constant().observer_ready(*obs, old(view)@)
                &&& obs_floor(obs.token) <= 2 * consumer_tok@.gen_consumed
            },
        ensures
            final(view)@.contains(old(view)@),
            out@.is_some() == ready,
            pub_hint.is_some() ==> ready,
            out@ matches Some(tr) ==> {
                let obs = tr.1@.0.observation();
                &&& observations::issued(tr, shared.constant().tail_reads)
                &&& obs.word == self.loc()
                &&& obs.ticket != pos_ticket
                &&& obs.ticket != (pos_ticket | RESIZING)
                &&& obs.seen == final(view)@
                &&& final(view)@.contains(obs.message)
                &&& consumer_tok@.gen_cover_stamp <= obs.stamp
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_read_tail_for_consume<T, S: SlotStorage<T>>(
        &self,
        pos_ticket: i64,
    ) -> bool {
        let ready;
        proof_decl! { let tracked mut read_out: Option<TailRead> = None; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    state.consumer_auth.agree(consumer_tok);
                    state.tail.get_timestamp_monotonic(before, consumer_tok@.gen_cover_view);
                }
                let (val, Ghost(load)) = self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.tail));
                let resizing_ticket = pos_ticket | RESIZING;
                ready = val != pos_ticket && val != resizing_ticket;
                proof {
                    if let Some((pr, obs, floor)) = pub_hint {
                        reveal(live_inv);
                        reveal(pub_valid);
                        reveal(gen_entry_valid_fields);
                        reveal(gen_intervals_valid);
                        let ghost consumed = consumer_tok@.gen_consumed;
                        let ghost gc = state.consumer_auth@.gen_stamp;
                        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, pr, state.pub_table@);
                        assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
                        let ghost (gp, _, _, pv) = state.pub_table@[consumed];
                        assert(state.generations.contains_key(gp));
                        assert(state.generations.contains_key(gc));
                        assert(gen_entry_valid(key, state, gp));
                        assert(gen_entry_valid(key, state, gc));
                        assert(gen_intervals_valid(state.generations));
                        let ghost eg = GenEntry::from_parts(state.generations[gp]);
                        if gp < gc {
                            assert(gen_frozen(eg) matches Some(fr) && fr <= GenEntry::from_parts(state.generations[gc]).fixed@.key.first);
                            assert(false);
                        }
                        assert(gc <= gp);
                        assert(eg.life.is_some());
                        let ghost lx = crate::queues::verus::growing_physical::life::Life::from_parts(eg.life.unwrap());
                        assert(lx.marks.contains_key(consumed) && Some(consumed) != lx.frozen);
                        let ghost granted = lx.marks[consumed]@.granted;
                        let ghost t_cov = choose |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                            && 2 * (consumed + 1) <= state.tails@.positions()[t]
                            && view_covers_tail(
                                state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                                granted, t,
                            );
                        view_covers_tail_seen(
                            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                            granted, t_cov,
                        );
                        ThreadView::contains_trans(before, pv, granted);
                        state.tail.get_timestamp_monotonic(before, granted);
                        assert(t_cov <= load.timestamp);
                        state.tails@.positions_cover(state.tail);
                        if t_cov < load.timestamp {
                            assert(state.tails@.positions()[t_cov] < state.tails@.positions()[load.timestamp]);
                        }
                        let ghost load_pos = state.tails@.positions()[load.timestamp];
                        assert(2 * consumed + 2 <= load_pos);
                        state.cycle_floor_auth.agree(floor);
                        observer_period_bounds(key, &state, obs, load.timestamp);
                        assert(load.timestamp <= state.tails@.tip());
                        if load.timestamp < state.tails@.tip() {
                            assert(load_pos < state.tails@.positions()[state.tails@.tip()]);
                        }
                        assert(load_pos - 2 * consumed < TICKET_PERIOD);
                        assert(RESIZING == 1) by (compute);
                        assert(pos_ticket <= i64::MAX - 1 && (pos_ticket | 1i64) == pos_ticket + 1) by (bit_vector)
                            requires pos_ticket & 1i64 == 0;
                        exact_wrapping_credit(pos_ticket, pos_ticket, 1i64, 2 * consumed, 2 * consumed);
                        assert(represents(resizing_ticket, 2 * consumed + 1));
                        assert(val != pos_ticket) by {
                            if val == pos_ticket {
                                same_position_before_recurrence(pos_ticket, 2 * consumed, load_pos);
                            }
                        };
                        assert(val != resizing_ticket) by {
                            if val == resizing_ticket {
                                same_position_before_recurrence(resizing_ticket, 2 * consumed + 1, load_pos);
                            }
                        };
                        assert(ready);
                    }
                    if ready {
                        state.tails@.positions_cover(state.tail);
                        let evidence = TicketEvidence { observation: TicketObservation {
                            word: self.loc(),
                            ticket: val,
                            stamp: load.timestamp,
                            message: load.message_view,
                            seen: view@,
                        } };
                        let tracked tr = register_tail_read(key, &mut state, evidence);
                        read_out = Some(tr);
                    }
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Tracked(read_out) }
        ready
    }
}
