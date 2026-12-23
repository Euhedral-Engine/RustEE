// verus: proven
//! One strong CAS with the matching interval of physical rights.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::shared::{Batch, Shared, Window, Witness, observer};
#[cfg(verus_keep_ghost)]
use super::super::verus::{ChunkGenerations, MpEpochHistory, MpTailHistory};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Life;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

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
            Tracked(witness): Tracked<&mut Witness<T, S>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(epochs): Tracked<&MpEpochHistory>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>>, Ghost(wanted): Ghost<i64>
            -> receipt: (Tracked<Option<Batch<T, S>>>, Ghost<UpdateData>)
        requires
            shared.constant() == window.context(observer(*old(witness))),
            self.loc() == window.words.tail(), instance == window.instance,
            window.ready(*epoch, *epochs, old(view)@),
            window.attempt::<SINGLE>(current, wanted, count),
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
                    &&& receipt.1@.load_timestamp == window.tail.observation().stamp
                    &&& 0 < count <= wanted && count % 2 == 0
                    &&& count == if wanted <= window.limit - window.position {
                        wanted as int
                    } else { window.limit - window.position }
                    &&& window.issued(receipt.0@.unwrap(), count, final(view)@)
                    &&& old(witness).is_some() ==> {
                        let old_state = old(witness).unwrap()@;
                        let state = final(witness).unwrap()@;
                        let ledger = state.1.1.1@;
                        &&& state.0.consumed == old_state.0.consumed
                        &&& state.0.points == old_state.0.points && state.0.empties == old_state.0.empties
                        &&& ledger.slots() == old_state.1.1.1@.slots() && ledger.base() == old_state.1.1.1@.base()
                        &&& ledger.has_tail(receipt.1@.load_timestamp + 1)
                        &&& ledger.generation_at(receipt.1@.load_timestamp + 1) == window.generation
                        &&& state.1.1.0@.tip() == receipt.1@.load_timestamp + 1
                        &&& state.1.1.0@.positions() == old_state.1.1.0@.positions().insert(
                            receipt.1@.load_timestamp + 1, window.position + count)
                        &&& update_success(old_state.1.0, state.1.0, old(view)@, final(view)@, current,
                            wrapping_add(current, count), Ordering::AcqRel, receipt.1@)
                    }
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
                let tracked (mut life, ((mut tail, (history, record)), mut auth)) =
                    Life::open_shared(key, state, instance);
                let ghost prior = tail;
                let tracked mut progress = MpTailHistory::with_tail(history, &tail);
                let tracked mut ledger = ChunkGenerations::with_tail(record, window.chunk, &tail);
                proof {
                    if witness.is_some() { auth.tracked_borrow().agree(witness.tracked_borrow()); }
                    let stamp = window.tail.observation().stamp;
                    assert(progress.before_recurrence(stamp));
                    ThreadView::contains_trans(before, window.sampled, window.tail.observation().seen);
                    tail.get_timestamp_monotonic(before, window.sampled);
                    assert(window.tail.recorded(tail, before));
                }
                let (status, _event) = claim_tail_word!(self, current, next, &mut *view, &mut tail);
                result = status;
                proof {
                    let operation = _event@;
                    let tracked won = Self::record_claim::<SINGLE>(prior, tail, *epoch, &mut progress, *epochs,
                        before, view@, window.tail, window.credit, window.words, (window.position, window.limit),
                        wanted, current, count, status, operation);
                    event = operation;
                    if status.is_ok() {
                        let tracked batch = window.commit(&mut life, &mut ledger, prior, history@, tail,
                            progress, won.tracked_unwrap(), before, *view, count, current, next, operation);
                        grant = Some(batch);
                        if witness.is_some() {
                            auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(),
                                (life, (tail, (Ghost(progress), Ghost(ledger)))));
                        }
                    } else {
                        grant = None;
                    }
                    state = life.share(key, ((tail, (Ghost(progress), Ghost(ledger))), auth));
                }
            });
        }};
        proof_with! { |= (Tracked(grant), Ghost(event)) }
        result
    }
}
