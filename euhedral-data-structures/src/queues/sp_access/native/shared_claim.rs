// verus: proven
//! One strong CAS with the matching interval of physical rights.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::shared::{
    Batch, Sample, Shared, Window, Witness, observer,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::{ChunkGenerations, MpTailHistory, claim_ticket_unfrozen};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Life;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{UpdateData, group_view_history, update_fail};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the physical slot types occur only in the erased reservation"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(witness): Tracked<&mut Witness<T, S>>, Tracked(reads): Tracked<&TicketInstance>,
            Tracked(sample): Tracked<Sample>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>>, Ghost(wanted): Ghost<i64>
            -> receipt: (Tracked<Option<Batch<T, S>>>, Ghost<UpdateData>)
        requires
            shared.constant() == window.context(observer(*old(witness))),
            self.loc() == window.words.tail(), instance == window.instance,
            *reads == window.reads, window.ready(sample, old(view)@),
            window.attempt::<SINGLE>(sample, current, wanted, count),
        ensures
            observer(*final(witness)) == observer(*old(witness)),
            old(witness).is_some() == final(witness).is_some(),
            final(view)@.contains(old(view)@),
            receipt.1@.success_order == Ordering::AcqRel,
            receipt.1@.failure_order == Some(Ordering::Relaxed),
            receipt.1@.weak == Some(false),
            receipt.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& window.won(sample, current, count, wanted, receipt.1@, receipt.0@.unwrap(),
                        *old(witness), *final(witness), old(view)@, final(view)@)
                },
                Err(other) => {
                    &&& other != current && *old(witness) == *final(witness)
                    &&& old(witness).is_some() ==> update_fail(old(witness).unwrap()@.1.0, final(witness).unwrap()@.1.0,
                        old(view)@, final(view)@, other, Ordering::Relaxed, receipt.1@)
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
        proof_decl! { let tracked grant; let ghost event; }
        let result;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked (mut life, (((mut tail, (history, record)), mut auth), (words, mut entries))) =
                    Life::open_shared(key, state, instance);
                let ghost prior = tail;
                let tracked mut progress = MpTailHistory::with_tail(history, &tail);
                let tracked mut ledger = ChunkGenerations::with_tail(record, window.chunk, &tail);
                proof {
                    if witness.is_some() { auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    let stamp = sample.0.1@.0.observation().stamp;
                    let sampled = sample.1@.observation().seen;
                    ThreadView::contains_trans(before, sampled, sample.0.1@.0.observation().seen);
                    ThreadView::contains_trans(before, sampled, window.key.initial);
                    ThreadView::contains_trans(sampled, sample.0.1@.0.observation().seen, sample.0.1@.0.observation().message);
                    observations::authenticate(&mut entries, reads, &sample.0, tail, progress, sampled);
                    tail.get_timestamp_monotonic(before, sampled);
                    assert(sample.0.1@.0.recorded(tail, before));
                    assert(progress.before_recurrence(stamp));
                }
                let (status, _event) = claim_tail_word!(self, current, next, &mut *view, &mut tail);
                result = status;
                proof {
                    let operation = _event@;
                    let tracked won = Self::record_claim::<SINGLE>(prior, tail, words.0, &mut progress, window.epochs,
                        before, view@, sample.0.1@.0, sample.1@, window.words, (sample.0.1@.1, window.limit),
                        wanted, current, count, status, operation);
                    event = operation;
                    if status.is_ok() {
                        claim_ticket_unfrozen(current, count);
                        observations::preserve(entries, *reads, prior, history@, tail, progress, before, view@, current,
                            next, operation, sample.0.1@.1 + count);
                        let tracked batch = window.commit(sample, &mut life, &mut ledger, prior, history@, tail,
                            progress, won.tracked_unwrap(), before, *view, count, current, next, operation);
                        grant = Some(batch);
                        if witness.is_some() {
                            auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(),
                                (life, (tail, (Ghost(progress), Ghost(ledger)))));
                        }
                    } else {
                        grant = None;
                    }
                    state = life.share(key, (((tail, (Ghost(progress), Ghost(ledger))), auth), (words, entries)));
                }
            });
        }};
        proof_with! { |= (Tracked(grant), Ghost(event)) }
        result
    }
}
