// verus: proven
//! Sampling, staging, and claiming ordinary producer credit under `LiveShared<T, S>`.

use super::ProducerState;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::queue_utils::{INCREMENT, RESIZING, mp_min_count, mp_room};
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ResizeClaim;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    CycleObserver, LiveBatch, LiveSample, LiveShared, LiveState, LiveWitness, ResizePhase,
    ResizePhaseTok, live_mp_inv_iff, open_live_words, register_chunk_read, witness_id,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_transitions::commit_stage_chunk;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{
    self, ChunkRead, StartBound, TailRead,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

verus! {
broadcast use {group_view_history, group_thread_view_axioms, live_mp_inv_iff};
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ProducerState<Chunk<T, S>> {
    #[inline(always)]
    #[verus_spec(pointer =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(bounded_chunk): Tracked<Option<&AtomicPointsTo<*mut Chunk<T, S>>>>,
            Tracked(witness): Tracked<&LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<ChunkRead<T, S>>
        requires
            self.tail_chunk_loc() == shared.constant().chunk_loc,
            shared.constant().observer == witness_id(*witness),
            shared.constant().words.bounded() == bounded_chunk.is_some(),
            bounded_chunk matches Some(bc) ==> shared.constant().bounded_chunk == Some(*bc),
            old(view)@.contains(shared.constant().base),
        ensures
            observations::chunk_issued(receipt@, shared.constant().chunk_reads),
            receipt@.1@.1 == pointer,
            receipt@.1@.2 == old(view)@,
            final(view)@.contains(old(view)@),
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                &&& snap.chunk.hist().get_value(receipt@.1@.0) == Some(pointer)
                &&& snap.chunk.get_timestamp(old(view)@) matches Some(f) && f <= receipt@.1@.0
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    fn mp_read_chunk(&self) -> *mut Chunk<T, S> {
        let pointer;
        proof_decl! { let tracked receipt; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                proof {
                    open_live_words(key, state);
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                }
                let tracked chunk_ref: &AtomicPointsTo<*mut Chunk<T, S>> = if key.words.bounded() {
                    bounded_chunk.tracked_unwrap()
                } else {
                    state.chunk_word.tracked_borrow()
                };
                let (loaded, Ghost(read)) = self.tail_chunk.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(chunk_ref));
                pointer = loaded;
                proof {
                    let ghost pt = state.chunk_pt(key);
                    assert(pt == *chunk_ref);
                    pt.get_timestamp_monotonic(before, key.base);
                    assert(pt.hist().get_value(read.timestamp) == Some(pointer));
                    receipt = register_chunk_read(key, &mut state, pointer, read, before);
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        pointer
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the chunk staging receipt"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(phase_tok): Tracked<&mut ResizePhaseTok<T, S>>,
            Tracked(lease): Tracked<&ChunkLease<T, S>>,
            Tracked(claim): Tracked<&ResizeClaim>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> wrote: Ghost<StoreData>
        requires
            self.tail_chunk_loc() == shared.constant().chunk_loc,
            !shared.constant().words.bounded(),
            shared.constant().observer == witness_id(*old(witness)),
            old(phase_tok).id() == shared.constant().phase_id,
            claim.sample().tail == shared.constant().words.tail(),
            old(phase_tok)@.frozen_at == Some(claim.sample().logical_tail),
            old(phase_tok)@.freeze_stamp == Some(claim.freeze().load_timestamp + 1),
            old(phase_tok)@.freeze_ticket == Some(claim.sample().ticket),
            old(phase_tok)@.freeze_view == Some(claim.freeze().store_message_view),
            old(phase_tok)@.staged_gen.is_none(),
            old(view)@.contains(claim.freeze().store_message_view),
            old(view)@.contains(shared.constant().base),
            old(view)@.contains(lease.initialized_at()),
            lease.binds(next),
            lease.chunk_value().slot_values().len() == shared.constant().slots,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(phase_tok).id() == shared.constant().phase_id,
            final(phase_tok)@ == (ResizePhase {
                staged_gen: Some(wrote@.timestamp),
                staged_lease: Some(*lease),
                staged_view: Some(final(view)@),
                ..old(phase_tok)@
            }),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_write_chunk(&self, next: *mut Chunk<T, S>) {
        proof_decl! { let ghost wrote; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof { open_live_words(key, state); }
                let tracked mut chunk_pt = state.chunk_word.tracked_unwrap();
                proof {
                    if witness.is_some() { state.auth.tracked_borrow().agree(witness.tracked_borrow()); }
                }
                let Ghost(w) = self.tail_chunk.store(next, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut chunk_pt));
                proof {
                    wrote = w;
                    state.chunk_word = Some(chunk_pt);
                    commit_stage_chunk(
                        key, prior_state, &mut state, phase_tok, lease, claim, witness,
                        before, view@, next, w,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof_with! { |= Ghost(wrote) }
        ()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(after_tail): Tracked<Option<&TailRead>>,
            Tracked(witness): Tracked<&LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> sample: Tracked<Option<LiveSample<T, S>>>
        requires
            shared.constant().observer == witness_id(*witness),
            shared.constant().observer_ready(*obs, old(view)@),
            after_tail matches Some(pr) ==> {
                &&& observations::issued(*pr, shared.constant().tail_reads)
                &&& old(view)@.contains(pr.1@.0.observation().seen)
            },
            self.tail_counter().loc() == shared.constant().words.tail(),
            self.epoch_counter().loc() == shared.constant().words.epoch(),
            self.tail_chunk_loc() == shared.constant().chunk_loc,
            shared.constant().words.bounded() ==> self.has_bounded_chunk() && shared.constant().bounded_chunk == Some(self.bounded_tail_word()),
        ensures
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            sample@.is_some() == result.is_some(),
            witness.is_some() ==> {
                let snap = witness.unwrap()@;
                &&& (crate::queues::verus::sp_credit::sees_latest(snap.tail, old(view)@, snap.tails.tip())
                    && snap.tail.hist().value(snap.tails.tip()) & RESIZING == 0 ==> result.is_some())
            },
            match result {
                Some((tail, epoch, chunk)) => {
                    let s = sample@.unwrap();
                    &&& shared.constant().sample_ready(s, *obs, final(view)@)
                    &&& s.has_tail_load() && s.has_epoch_load()
                    &&& s.tail.1@.0.observation().seen.contains(old(view)@)
                    &&& tail == s.tail.1@.0.observation().ticket
                    &&& epoch == s.epoch.1@.0.observation().ticket
                    &&& chunk == s.chunk.1@.1
                    &&& (after_tail matches Some(pr) ==> pr.1@.1 <= s.tail.1@.1)
                    &&& (witness.is_some() ==> {
                        let snap = witness.unwrap()@;
                        &&& snap.tail.hist().get_value(s.tail.1@.0.observation().stamp) == Some(tail)
                        &&& s.tail.1@.1 == snap.tails.positions()[s.tail.1@.0.observation().stamp]
                        &&& snap.tail.get_timestamp(old(view)@) matches Some(tf) ==> tf <= s.tail.1@.0.observation().stamp
                        &&& snap.epoch.hist().get_value(s.epoch.1@.0.observation().stamp) == Some(epoch)
                        &&& s.epoch.1@.1 == snap.epochs.positions()[s.epoch.1@.0.observation().stamp]
                        &&& snap.epoch.get_timestamp(old(view)@) matches Some(ef) ==> ef <= s.epoch.1@.0.observation().stamp
                        &&& snap.chunk.hist().get_value(s.chunk.1@.0) == Some(chunk)
                        &&& snap.chunk.get_timestamp(old(view)@) matches Some(cf) ==> cf <= s.chunk.1@.0
                    })
                },
                None => true,
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_sample(&self) -> Option<(i64, i64, *mut Chunk<T, S>)> {
        proof_decl! {
            let tracked tail_read;
            let tracked epoch_read;
            let tracked chunk_read;
            let tracked tail_load;
            let tracked epoch_load;
        }
        let tail = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(after_tail), Tracked(witness), Tracked(&mut *view) => (Tracked(tail_read), Tracked(tail_load)) }
            self.tail_word().mp_read_tail::<T, S>()
        };
        if tail & RESIZING != 0 {
            return {
                proof_with! { |= Tracked(None) }
                None
            };
        }
        proof_decl! { let ghost tail_seen = view@; }
        let epoch = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&tail_read), Tracked(witness), Tracked(&mut *view) => (Tracked(epoch_read), Tracked(epoch_load)) }
            self.epoch_word().mp_read_epoch::<T, S>()
        };
        proof_decl! {
            let ghost sampled = view@;
            let tracked bc = if shared.constant().words.bounded() {
                Some(self.borrow_bounded_tail_word_ref())
            } else {
                None
            };
        }
        let chunk = {
            proof_with! { Tracked(shared), Tracked(bc), Tracked(witness), Tracked(&mut *view) => Tracked(chunk_read) }
            self.producer_cursor().mp_read_chunk()
        };
        proof_decl! {
            ThreadView::contains_trans(view@, sampled, tail_seen);
            ThreadView::contains_trans(view@, tail_seen, old(view)@);
            ThreadView::contains_trans(view@, sampled, shared.constant().base);
            if obs.anchor.is_some() {
                ThreadView::contains_trans(view@, sampled, obs.anchor.unwrap().1@.0.observation().seen);
            }
            if witness.is_some() {
                let snap = witness.unwrap()@;
                snap.epoch.get_timestamp_monotonic(tail_seen, old(view)@);
                snap.chunk.get_timestamp_monotonic(sampled, tail_seen);
                snap.chunk.get_timestamp_monotonic(sampled, old(view)@);
            }
        }
        proof_with! { |= Tracked(Some(LiveSample {
            tail: tail_read, epoch: epoch_read, chunk: chunk_read,
            tail_load: Some(tail_load), epoch_load: Some(epoch_load),
        })) }
        Some((tail, epoch, chunk))
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(obs): Tracked<&CycleObserver>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(sample): Tracked<LiveSample<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(call_start_view): Ghost<ThreadView>
            -> receipt: (Tracked<Option<LiveBatch<T, S>>>, Tracked<Option<StartBound>>, Tracked<Option<TailRead>>, Ghost<Option<UpdateData>>)
        requires
            shared.constant().observer == witness_id(*old(witness)),
            old(view)@.contains(call_start_view),
            call_start_view.contains(shared.constant().base),
            shared.constant().observer_ready(*obs, old(view)@),
            shared.constant().sample_ready(sample, *obs, old(view)@),
            sample.has_tail_load(),
            self.tail_counter().loc() == shared.constant().words.tail(),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= wanted as nat
                || !SINGLE && sample.epoch.1@.1 - sample.tail.1@.1 <= budget_count(*old(budget)) as int,
            chunk == sample.chunk.1@.1,
            tail == sample.tail.1@.0.observation().ticket,
            limit == sample.epoch.1@.0.observation().ticket,
            limit != tail,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            shared.constant().observer_ready(*obs, final(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            receipt.0@.is_some() == result.is_some(),
            receipt.1@.is_some() == result.is_some(),
            receipt.2@.is_some() == result.is_some(),
            match result {
                Some((pointer, start, count)) => {
                    &&& pointer == chunk && start == tail
                    &&& 0 < count <= wanted && count % 2 == 0
                    &&& count <= shared.constant().words.window()
                    &&& !SINGLE ==> count <= sample.epoch.1@.1 - sample.tail.1@.1
                    &&& count == if SINGLE {
                        INCREMENT
                    } else if wanted < vstd::wrapping::i64_specs::wrapping_sub(limit, tail) {
                        wanted
                    } else {
                        vstd::wrapping::i64_specs::wrapping_sub(limit, tail)
                    }
                    &&& budget_count(*final(budget)) == budget_count(*old(budget)) - count as nat
                    &&& shared.constant().batch_ok(
                        receipt.0@.unwrap(), chunk, sample.tail.1@.1, count as int, final(view)@,
                    )
                    &&& observations::start_bound_issued(receipt.1@.unwrap(), shared.constant().start_bounds)
                    &&& receipt.1@.unwrap().1@ == (call_start_view, receipt.3@.unwrap().load_timestamp, sample.tail.1@.1)
                    &&& observations::issued(receipt.2@.unwrap(), shared.constant().tail_reads)
                    &&& receipt.2@.unwrap().1@.0.observation().ticket & RESIZING == 0
                    &&& receipt.2@.unwrap().1@.0.observation().seen == final(view)@
                    &&& receipt.2@.unwrap().1@.1 == sample.tail.1@.1 + count
                    &&& receipt.3@.is_some()
                    &&& receipt.3@.unwrap().success_order == Ordering::AcqRel
                    &&& receipt.3@.unwrap().failure_order == Some(Ordering::Relaxed)
                    &&& receipt.3@.unwrap().weak == Some(false)
                    &&& old(witness).is_some() ==> {
                        let old_snap = old(witness).unwrap()@;
                        let new_snap = final(witness).unwrap()@;
                        &&& new_snap.tails.tip() == receipt.3@.unwrap().load_timestamp + 1
                        &&& new_snap.tails.positions() == old_snap.tails.positions().insert(
                            receipt.3@.unwrap().load_timestamp + 1, sample.tail.1@.1 + count)
                        &&& new_snap.tail.hist().is_max_timestamp(new_snap.tails.tip())
                        &&& new_snap.epoch == old_snap.epoch && new_snap.epochs == old_snap.epochs
                        &&& new_snap.chunk == old_snap.chunk
                        &&& new_snap.head == old_snap.head
                        &&& update_success(old_snap.tail, new_snap.tail, old(view)@, final(view)@,
                            tail, wrapping_add(tail, count), Ordering::AcqRel, receipt.3@.unwrap())
                    }
                },
                None => {
                    &&& budget_count(*final(budget)) == budget_count(*old(budget))
                    &&& *old(witness) == *final(witness)
                    &&& (SINGLE || vstd::wrapping::i64_specs::wrapping_sub(limit, tail) > 0)
                        ==> receipt.3@.is_some()
                    &&& (old(witness).is_some() && receipt.3@.is_some()) ==> exists |other: i64| other != tail &&
                        #[trigger] update_fail(old(witness).unwrap()@.tail, final(witness).unwrap()@.tail,
                            old(view)@, final(view)@, other, Ordering::Relaxed, receipt.3@.unwrap())
                },
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn mp_try_claim<const SINGLE: bool>(
        &self,
        tail: i64,
        limit: i64,
        chunk: *mut Chunk<T, S>,
        wanted: i64,
    ) -> Option<(*mut Chunk<T, S>, i64, i64)> {
        let count = if SINGLE {
            INCREMENT
        } else {
            let room = mp_room(limit, tail);
            if room <= 0 {
                return {
                    proof_with! { |= (Tracked(None), Tracked(None), Tracked(None), Ghost(None)) }
                    None
                };
            }
            proof_decl! {
                if sample.epoch.1@.1 - sample.tail.1@.1 <= i64::MAX {
                    crate::queues::verus::sp_credit::exact_ticket_distance(
                        tail, limit, sample.tail.1@.1, sample.epoch.1@.1,
                    );
                }
            }
            mp_min_count(wanted, room)
        };
        proof_decl! { let tracked grant; let tracked start_bound; let tracked end_read; let ghost event; }
        let claim = {
            proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *budget), Tracked(&mut *witness),
            Tracked(sample), Tracked(&mut *view), Ghost(call_start_view), Ghost(wanted)
            => (Tracked(grant), Tracked(start_bound), Tracked(end_read), Ghost(event)) }
            self.tail_word()
                .mp_claim_shared::<T, S, SINGLE>(tail, count)
        };
        proof_with! { |= (Tracked(grant), Tracked(start_bound), Tracked(end_read), Ghost(Some(event))) }
        match claim {
            Ok(_) => Some((chunk, tail, count)),
            Err(_) => None,
        }
    }
}
