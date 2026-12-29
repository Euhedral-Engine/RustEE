// verus: proven
//! One strong CAS with the matching interval of physical rights under `LiveShared<T, S>`.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::coherence::read_in_range;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::cycle_budget::{CycleBudgetTok, budget_count, budget_id};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live::{
    CycleObserver, LiveBatch, LiveSample, LiveShared, LiveState, LiveWitness,
    authenticate_observer, live_mp_inv_iff, observer_period_bounds, open_live_words, witness_id,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live_transitions::commit_claim;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, StartBound, TailRead};
#[cfg(verus_keep_ghost)]
use super::super::verus::{MpTailHistory, claim_ticket_unfrozen};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{INCREMENT, RESIZING};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    UpdateData, group_view_history, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {
broadcast use {group_view_history, group_thread_view_axioms, live_mp_inv_iff};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the physical slot types occur only in the erased reservation"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(call_start_view): Ghost<ThreadView>,
            Ghost(wanted): Ghost<i64>
            -> receipt: (Tracked<Option<LiveBatch<T, S>>>, Tracked<Option<StartBound>>, Tracked<Option<TailRead>>, Ghost<UpdateData>)
        requires
            self.loc() == shared.constant().words.tail(),
            shared.constant().observer == witness_id(*old(witness)),
            old(view)@.contains(call_start_view),
            call_start_view.contains(shared.constant().base),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= count as nat,
            current == sample.tail.1@.0.observation().ticket,
            current != sample.epoch.1@.0.observation().ticket,
            0 < wanted, wanted % 2 == 0,
            if SINGLE {
                wanted == INCREMENT && count == INCREMENT
            } else {
                let room = wrapping_sub(sample.epoch.1@.0.observation().ticket, current);
                0 < room && count == if wanted < room { wanted } else { room }
            },
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            receipt.3@.success_order == Ordering::AcqRel,
            receipt.3@.failure_order == Some(Ordering::Relaxed),
            receipt.3@.weak == Some(false),
            receipt.0@.is_some() == result.is_ok(),
            receipt.1@.is_some() == result.is_ok(),
            receipt.2@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - count as nat
                    &&& 0 < count <= wanted && count % 2 == 0
                    &&& count <= shared.constant().words.window()
                    &&& receipt.3@.load_timestamp == sample.tail.1@.0.observation().stamp
                    &&& shared.constant().batch_ok(
                        receipt.0@.unwrap(), sample.chunk.1@.1, sample.tail.1@.1, count as int, final(view)@,
                    )
                    &&& observations::start_bound_issued(receipt.1@.unwrap(), shared.constant().start_bounds)
                    &&& receipt.1@.unwrap().1@ == (call_start_view, receipt.3@.load_timestamp, sample.tail.1@.1)
                    &&& observations::issued(receipt.2@.unwrap(), shared.constant().tail_reads)
                    &&& receipt.2@.unwrap().1@.0.observation().ticket & RESIZING == 0
                    &&& receipt.2@.unwrap().1@.0.observation().seen == final(view)@
                    &&& receipt.2@.unwrap().1@.1 == sample.tail.1@.1 + count
                    &&& old(witness).is_some() ==> {
                        let old_snap = old(witness).unwrap()@;
                        let new_snap = final(witness).unwrap()@;
                        &&& new_snap.tails.tip() == receipt.3@.load_timestamp + 1
                        &&& new_snap.tails.positions() == old_snap.tails.positions().insert(
                            receipt.3@.load_timestamp + 1, sample.tail.1@.1 + count)
                        &&& new_snap.tail.hist().is_max_timestamp(new_snap.tails.tip())
                        &&& new_snap.epoch == old_snap.epoch && new_snap.epochs == old_snap.epochs
                        &&& new_snap.chunk == old_snap.chunk
                        &&& new_snap.head == old_snap.head
                        &&& update_success(old_snap.tail, new_snap.tail, old(view)@, final(view)@,
                            current, wrapping_add(current, count), Ordering::AcqRel, receipt.3@)
                    }
                },
                Err(other) => {
                    &&& other != current
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                    &&& *old(witness) == *final(witness)
                    &&& old(witness).is_some() ==> update_fail(
                        old(witness).unwrap()@.tail, final(witness).unwrap()@.tail,
                        old(view)@, final(view)@, other, Ordering::Relaxed, receipt.3@,
                    )
                },
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_claim_shared<T, S: SlotStorage<T>, const SINGLE: bool>(
        &self,
        current: i64,
        count: i64,
    ) -> Result<i64, i64> {
        let next = current.wrapping_add(count);
        proof_decl! {
            let tracked grant;
            let tracked start_bound;
            let tracked end_read;
            let ghost event;
            let tracked mut sample = sample;
            let tracked tail_load = sample.tail_load.tracked_take();
        }
        let result;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                let ghost prior_tail = state.tail;
                proof { open_live_words(key, state); }
                let tracked mut progress = MpTailHistory::with_tail(state.tails, &state.tail);
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    authenticate_observer(key, &state, obs, before);
                    assert(tail_load.matches_read(sample.tail, sample.tail.1@.0.observation()));
                    let tail_stamp = sample.tail.1@.0.observation().stamp;
                    let epoch_stamp = sample.epoch.1@.0.observation().stamp;
                    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
                    observations::authenticate_word(
                        &state.tail_reads, &state.tail_reads_inst, &sample.tail,
                        state.tail, state.tails@.positions(), before,
                    );
                    observations::authenticate_word(
                        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch,
                        state.epoch, state.epochs@.positions(), before,
                    );
                    state.tails@.positions_cover(state.tail);
                    if 0 <= state.cycle_floor.value() {
                        observer_period_bounds(key, &state, obs, tail_stamp);
                        assert(state.tails@.before_recurrence(tail_stamp));
                    }
                    if state.tail.hist().is_max_timestamp(tail_stamp) {
                        assert(state.tails@.tip() == tail_stamp);
                        super::super::verus::multi_producer::coherence::coherent_epoch_bounds(
                            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, epoch_stamp,
                        );
                        super::super::verus::multi_producer::distinct_tickets_differ_in_position(
                            current, sample.epoch.1@.0.observation().ticket,
                            sample.tail.1@.1, sample.epoch.1@.1, key.words.window() as int,
                        );
                    }
                }
                let tracked limit = super::shared_sample::ReservationLimit::tail(
                    key, &state, &sample, *obs, before, tail_load,
                );
                let tracked mut tail = state.tail;
                let (status, _event) = claim_tail_word!(self, current, next, &mut *view, &mut tail, limit);
                result = status;
                proof {
                    state.tail = tail;
                    let operation = _event@;
                    if status.is_ok() {
                        assert(prior_tail.hist().contains_timestamp(operation.load_timestamp));
                        progress.update_is_current(prior_tail, state.tail, next, operation);
                    }
                    let tracked won = Self::record_claim::<SINGLE>(
                        prior_tail, state.tail, state.epoch, &mut progress, state.epochs@,
                        before, view@, sample.tail.1@.0, sample.epoch.1@.0, key.words,
                        (sample.tail.1@.1, sample.epoch.1@.1), wanted, current, count, status, operation,
                    );
                    event = operation;
                    ThreadView::contains_trans(view@, before, key.base);
                    if obs.anchor.is_some() {
                        ThreadView::contains_trans(view@, before, obs.anchor.unwrap().1@.0.observation().seen);
                    }
                    if status.is_ok() {
                        claim_ticket_unfrozen(current, count);
                        let tracked (batch, sb, er) = commit_claim(
                            key, prior_state, &mut state, progress, won.tracked_unwrap(), budget,
                            sample, obs, witness, *view, call_start_view, before, current, next, count, operation,
                        );
                        grant = Some(batch);
                        start_bound = Some(sb);
                        end_read = Some(er);
                    } else {
                        grant = None;
                        start_bound = None;
                        end_read = None;
                    }
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= (Tracked(grant), Tracked(start_bound), Tracked(end_read), Ghost(event)) }
        result
    }
}
