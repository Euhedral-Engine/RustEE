// verus: proven
//! Shared multi-producer atomic operations under `LiveShared<T, S>`:
//! bounded full check, epoch renewal, freeze, epoch install, reopen with first slot, and head release.

use super::QueueWord;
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
use super::super::verus::multi_producer::cycle_budget::{CycleBudgetTok, budget_count, budget_id};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::head_cover::{renewal_distance, renewal_fits_from_head};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live::{
    ConsumerGenStart, ConsumerHeadState, ConsumerHeadTok, CycleObserver, EpochRead, FreezeCustody,
    FrozenLinkHandoff, GenFixed, HeadRead, LiveBatch, LiveSample, LiveShared, LiveSlots, LiveState,
    LiveWitness, ResizePhase, ResizePhaseTok, authenticate_observer, live_mp_inv_iff,
    observer_period_bounds, open_live_words, register_epoch_read, witness_id,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live_transitions::{
    commit_finish, commit_freeze, commit_head_release, commit_install, commit_renew,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, TailRead};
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
use crate::queues::verus::growing_physical::shares::guarded_key;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    TICKET_PERIOD, exact_wrapping_credit, published_latest, represents, sees_latest,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::{
    bounded_full_distance, exact_observed_head_distance, same_position_before_recurrence,
    unsigned_ticket_distance,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, update_fail,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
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
    /// Checks bounded refusal from an authenticated tail/head sample under `CycleObserver`.
    #[inline(always)]
    #[verus_verify]
    #[verus_spec(full =>
        with Ghost(tail_ticket): Ghost<i64>, Ghost(head_ticket): Ghost<i64>,
            Ghost(tail_pos): Ghost<int>, Ghost(head_pos): Ghost<int>
        requires
            0 < window,
            represents(tail_ticket, tail_pos),
            represents(head_ticket, head_pos),
            used == unsigned_ticket_distance(tail_ticket, head_ticket),
            used >= window as u64,
            head_pos - tail_pos < TICKET_PERIOD - window,
        ensures
            full == (used == window as u64),
            full ==> window <= tail_pos - head_pos,
            full ==> (tail_pos - head_pos) % TICKET_PERIOD == window,
            full && tail_pos - head_pos < TICKET_PERIOD ==> tail_pos - head_pos == window,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_bounded_full_shared(&self, used: u64, window: i64) -> bool {
        let full = used <= window as u64;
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
            Tracked(view): Tracked<&mut ViewSeen>
            -> renewed: (Tracked<Option<EpochRead>>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.epoch(),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(*sample, *obs, old(view)@),
            shared.constant().head_read_ok(*head_read, *obs),
            old(view)@.contains(head_read.1@.0.observation().seen),
            current == sample.epoch.1@.0.observation().ticket == sample.tail.1@.0.observation().ticket,
            head == head_read.1@.0.observation().ticket,
            window == shared.constant().words.window(),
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
                },
                Err(_) => {
                    &&& *final(witness) == *old(witness)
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
            open_atomic_invariant!(shared.inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let ghost head_right = HeadRight::from_parts(state.head);
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    let epoch_stamp = sample.epoch.1@.0.observation().stamp;
                    let head_stamp = head_read.1@.0.observation().stamp;
                    observer_period_bounds(key, &state, obs, epoch_stamp);
                    observer_period_bounds(key, &state, obs, head_stamp);
                    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
                    observations::authenticate_word(
                        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch,
                        state.epoch, state.epochs@.positions(), before,
                    );
                    observations::authenticate_word(
                        &state.head_reads, &state.head_reads_inst, head_read,
                        head_right.word(), head_right.positions(), before,
                    );
                    renewal_distance(
                        state.tails@, state.tail, state.epochs@, state.epoch, head_right, window as int,
                        current, epoch_stamp, head_read.1@.0, before,
                    );
                    renewal_fits_from_head(
                        state.tails@, state.tail, state.epochs@, state.epoch, head_right, window as int,
                        before, head_read.1@.0, current,
                    );
                }
                let tracked mut epoch = state.epoch;
                let tracked mut epochs = MpEpochHistory::with_epoch(state.epochs, &epoch);
                let (res, Ghost(up)) = self.0.compare_exchange(
                    current, next, Ordering::AcqRel, Ordering::Relaxed,
                    Tracked(&mut *view), Tracked(&mut epoch),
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
                    if res.is_ok() {
                        assert(prior_state.epoch.hist().get_value(up.load_timestamp) == Some(current));
                        exact_observed_head_distance(current, head, sample.epoch.1@.1, head_read.1@.1);
                        epochs.record_renewal(
                            prior_state.epoch, state.epoch, before, sample.epoch.1@.0,
                            next, up, head_read.1@.1 + window,
                        );
                        let ghost ev = TicketEvidence { observation: TicketObservation {
                            word: self.loc(), ticket: next, stamp: up.load_timestamp + 1,
                            message: up.store_message_view, seen: view@,
                        } };
                        assert(ev.observation() == ev.observation);
                        commit_renew(
                            key, prior_state, &mut state, epochs, head_read, witness,
                            before, view@, current, next, up,
                        );
                        coherent_epoch_bounds(
                            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
                            window as int, sample.epoch.1@.0.observation().stamp,
                        );
                        same_position_before_recurrence(current, sample.tail.1@.1, sample.epoch.1@.1);
                        assert(sample.tail.1@.1 == sample.epoch.1@.1);
                        assert(sample.tail.1@.1 < head_read.1@.1 + window);
                        assert(next != current) by {
                            if next == current {
                                same_position_before_recurrence(current, sample.tail.1@.1, head_read.1@.1 + window);
                            }
                        };
                        assert(state.epoch.hist().get(up.load_timestamp + 1) == Some((next, up.store_message_view)));
                        assert(ev.recorded(state.epoch, view@));
                        let tracked er = register_epoch_read(key, &mut state, ev);
                        epoch_receipt = Some(er);
                    } else {
                        epoch_receipt = None;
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
            Ghost(config): Ghost<Config>
            -> frozen: (Tracked<Option<FreezeCustody<T, S>>>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.tail(),
            !shared.constant().words.bounded(),
            config.valid_credit_window(), !config.bounded_mode(),
            config.credit_window() == shared.constant().words.window(),
            shared.constant().observer == witness_id(*old(witness)),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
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
                    &&& custody.phase@.installed_epoch.is_none()
                    &&& custody.phase@.staged_gen.is_none()
                    &&& custody.phase@.staged_lease.is_none()
                    &&& custody.phase@.staged_view.is_none()
                    &&& custody.head_read == head_read
                    &&& meta.pointer == sample.chunk.1@.1
                    &&& meta.owner.0 == Some(meta.owner.1@)
                    &&& meta.owner.1@.binds(meta.pointer)
                    &&& slots.len() == shared.constant().slots
                    &&& meta.key.slots() == shared.constant().slots
                    &&& final(view)@.contains(meta.owner.1@.initialized_at())
                    &&& custody.take.id() == shared.constant().take_id.unwrap() && !custody.take@.pending
                    &&& final(view)@.contains(custody.take@.view)
                    &&& custody.share.resource() == meta.owner
                    &&& custody.link_right.position == sample.tail.1@.1 / 2
                    &&& S::link_cell_vacant(slots, link_slot, custody.cell)
                    &&& custody.successor.loc() == meta.owner.1@.chunk_value().successor_location()
                    &&& custody.successor.loc() == custody.claim.sample().successor_cell
                    &&& custody.successor.hist().is_max_timestamp(custody.successor_empty)
                    &&& custody.successor.hist().get_value(custody.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
                    &&& sees_latest(custody.successor, final(view)@, custody.successor_empty)
                    &&& custody.exchange.namespace() == shared.constant().exchange_ns
                    &&& custody.exchange.constant().link == crate::queues::core::assembly::chunk_link::SlotRight::<T, S>::link_test()
                    &&& custody.exchange.constant().marker.is_none()
                    &&& custody.exchange.constant().prior.loc() == custody.claim.sample().link_slot
                    &&& custody.exchange.constant().prior.loc() == slots[link_slot as int].link_location()
                    &&& custody.exchange.constant().prior.hist().get_value(custody.vacant_stamp) == Some(S::link_vacancy())
                    &&& sees_latest(custody.exchange.constant().prior, final(view)@, custody.vacant_stamp)
                    &&& final(view)@.contains(custody.exchange.constant().prior.hist().thread_view(custody.vacant_stamp))
                    &&& custody.writer.id() == custody.exchange.constant().sender && custody.writer@.is_none()
                    &&& custody.reader.id() == custody.exchange.constant().receiver && custody.reader@.is_none()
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
        proof_decl! { let tracked out_custody; let ghost event; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let ghost tail_stamp = sample.tail.1@.0.observation().stamp;
                let ghost epoch_stamp = sample.epoch.1@.0.observation().stamp;
                let ghost l = sample.tail.1@.1;
                let ghost rsample = state.ledger@.resize_sample(
                    key.words.epoch(), tail_stamp, epoch_stamp, current, l, key.words.window(),
                );
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    observer_period_bounds(key, &state, obs, tail_stamp);
                    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
                    observations::authenticate_word(
                        &state.tail_reads, &state.tail_reads_inst, &sample.tail,
                        state.tail, state.tails@.positions(), before,
                    );
                    observations::authenticate_word(
                        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch,
                        state.epoch, state.epochs@.positions(), before,
                    );
                    coherent_epoch_bounds(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, epoch_stamp,
                    );
                    same_position_before_recurrence(current, sample.tail.1@.1, sample.epoch.1@.1);
                }
                let tracked mut tail = state.tail;
                let tracked mut progress = MpTailHistory::with_tail(state.tails, &tail);
                proof {
                    progress.observed_before_recurrence(tail, sample.tail.1@.0, before);
                }
                let (res, Ghost(up)) = self.0.compare_exchange(
                    current, frozen_val, Ordering::AcqRel, Ordering::Relaxed,
                    Tracked(&mut *view), Tracked(&mut tail),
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
                            sample, head_read, obs, witness, *view, before, current, up,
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
            open_atomic_invariant!(shared.inner() => parts => {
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
    /// installs the pre-built new generation, deposits consumer handoff tokens, and returns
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
            Tracked(link_handoff): Tracked<ViewAt<FrozenLinkHandoff<T, S>>>,
            Tracked(life_new): Tracked<LiveSlots<T, S>>,
            Tracked(succ_new): Tracked<AtomicPointsTo<*mut Chunk<T, S>>>,
            Ghost(succ_empty_new): Ghost<nat>,
            Tracked(consumer_start_new): Tracked<ViewAt<ConsumerGenStart<T, S>>>,
            Ghost(meta_new): Ghost<GenFixed<T, S>>,
            Ghost(staged_gen): Ghost<nat>,
            Ghost(staged_view): Ghost<ThreadView>,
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
            phase_tok@.staged_view == Some(staged_view),
            old(view)@.contains(claim.freeze().store_message_view),
            old(view)@.contains(claim.linked().unwrap().message_view),
            claim.linked().unwrap().message_view.contains(claim.installed().unwrap().1),
            old(view)@.contains(staged_view),
            claim.sample().ticket & RESIZING == 0,
            represents(claim.sample().ticket, claim.sample().logical_tail),
            ({
                let slots = meta_new.owner.1@.chunk_value().slot_values();
                &&& meta_new.owner.0 == Some(meta_new.owner.1@)
                &&& meta_new.owner.1@.binds(meta_new.pointer)
                &&& slots.len() == shared.constant().slots
                &&& S::accepts(meta_new.key, slots)
                &&& meta_new.key.first == claim.sample().logical_tail / 2
                &&& meta_new.key.slots() == shared.constant().slots
                &&& forall |i: int| 0 <= i < shared.constant().slots
                    ==> #[trigger] meta_new.key.cells[i] == S::physical_cell(slots[i])
                &&& meta_new.key.empty == S::link_vacancy()
                &&& S::is_link(meta_new.key.link)
                &&& meta_new.instance == life_new.instance
                &&& meta_new.born_tail_stamp == claim.freeze().load_timestamp + 2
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
                &&& sees_latest(succ_new, old(view)@, succ_empty_new)
                &&& old(view)@.contains(meta_new.owner.1@.initialized_at())
                &&& old(view)@.contains(meta_new.key.initial)
                &&& take.id() == shared.constant().take_id.unwrap() && !take@.pending
                &&& old(view)@.contains(take@.view)
            }),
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
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_finish_shared<T, S: SlotStorage<T>>(&self) -> i64 {
        let prev;
        proof_decl! { let tracked batch; let tracked end_read; let ghost event; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => parts => {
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
                    state.chunk_word.unwrap().get_timestamp_monotonic(before, staged_view);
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
                    let tracked (b, er) = commit_finish(
                        key, prior_state, &mut state, phase_tok, progress, budget, claim, take,
                        link_handoff, life_new, succ_new, succ_empty_new, consumer_start_new,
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

    /// Publishes the consumer head under `LiveShared<T, S>` once `covering_read` covers `pos`.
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
            Tracked(covering_read): Tracked<&TailRead>,
            Ghost(pos): Ghost<int>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires
            self.loc() == shared.constant().words.head(),
            shared.constant().observer == witness_id(*old(witness)),
            old(consumer_tok).id() == shared.constant().consumer_id,
            old(consumer_tok)@.head_pos <= pos <= 2 * old(consumer_tok)@.gen_consumed,
            old(view)@.contains(old(consumer_tok)@.head_view),
            observations::issued(*covering_read, shared.constant().tail_reads),
            covering_read.1@.0.observation().ticket & RESIZING == 0,
            pos <= covering_read.1@.1,
            old(view)@.contains(covering_read.1@.0.observation().seen),
            forall |i: usize| i < shared.constant().slots
                && #[trigger] old(consumer_tok)@.gen_vacated.contains_key(i)
                && 2 * old(consumer_tok)@.gen_vacated[i].ticket < pos
                ==> old(view)@.contains(old(consumer_tok)@.gen_vacated[i].seen),
            represents(value, pos), pos % 2 == 0,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(consumer_tok).id() == shared.constant().consumer_id,
            final(consumer_tok)@ == (ConsumerHeadState {
                head_tip: write@.timestamp, head_pos: pos, head_view: final(view)@, ..old(consumer_tok)@
            }),
            final(view)@.contains(old(view)@),
            write@.order == Ordering::Release,
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "called by checked multi-producer head-release proofs"
    )]
    pub(in crate::queues) fn mp_publish_head_shared<T, S: SlotStorage<T>>(&self, value: i64) {
        proof_decl! { let ghost wrote; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => parts => {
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
                    commit_head_release(
                        key, prior_state, &mut state, consumer_tok, covering_read,
                        value, pos, before, view@, w, witness,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Ghost(wrote) }
        ()
    }
}
