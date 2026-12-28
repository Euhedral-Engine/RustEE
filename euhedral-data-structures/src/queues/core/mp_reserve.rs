// verus: proven
//! Verified bounded multi-producer reservation and offer operations on `Core`.

use super::assembly::BoundedMpCoreLoan;
use super::{Core, QueueWord, SlotStorage, TaggedSlot};
use crate::queues::QueueWrite;
use crate::queues::chunk::bounded_mp_ops::BoundedMpSlot;
use crate::queues::chunk::bounded_mp_types::{
    BoundedMpAccess, ClaimReceipt, OwnsOccurrence, Refusal, Reservation,
};
use crate::queues::queue_utils::{INCREMENT, mp_used};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type BoundedMpOfferOutcome<T> = (
    Result<(), T>,
    Tracked<Option<Reservation<T>>>,
    Ghost<Option<Refusal<T>>>,
    Tracked<Option<OwnsOccurrence<T>>>,
);

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Retries bounded multi-producer tail reservation until it claims a slot or witnesses full.
    #[inline(always)]
    #[allow(
        clippy::type_complexity,
        clippy::redundant_pattern_matching,
        reason = "ghost receipts erase from native Rust and Result::is_ok/is_err lacks opens_invariants none in vstd"
    )]
    #[verifier::exec_allows_no_decreases_clause]
    pub(in crate::queues) fn mp_claim_bounded_loop(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(writer): Tracked<&mut QueueWrite>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (
        Option<i64>,
        Tracked<Option<ClaimReceipt<T, S>>>,
        Ghost<Option<Refusal<T>>>,
        Tracked<Option<OwnsOccurrence<T>>>,
    ))
        requires
            access.matches_core(self),
            old(writer).id() == access.credential_id(), old(writer).ready(),
        ensures
            final(view)@.contains(old(view)@),
            out.1@ matches Some(claim) ==> old(writer).reserved(final(writer), claim.position),
            out.0.is_none() ==> *final(writer) == *old(writer),
            out.0.is_none() && old(writer).progress().is_some() ==> old(writer).progress().unwrap().tail >= access.capacity(),
            out.0.is_some() == out.1@.is_some(),
            out.0.is_some() == out.2@.is_none(),
            out.0.is_some() == out.3@.is_none(),
            out.0 matches Some(tail_word) ==> {
                &&& out.1@.unwrap().valid(access, owned.occurrence().value, final(view)@)
                &&& out.1@.unwrap().occ == owned.occurrence()
                &&& owned.precedes(access.ledger_id(), out.1@.unwrap().position)
                &&& out.1@.unwrap().tail_word == tail_word
            },
            out.0 is None ==> {
                &&& out.2@.unwrap().observes(access.ledger_id(), access.queue_id(), access.capacity())
                &&& out.3@.unwrap() == owned
            },
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let tracked mut pending_owned: Option<OwnsOccurrence<T>> = Some(owned);
        let window = self.bounded_offer_window();
        loop
            invariant
                access.matches_core(self),
                *writer == *old(writer), old(writer).id() == access.credential_id(), old(writer).ready(),
                view@.contains(old(view)@),
                pending_owned == Some(owned),
                window as int == access.key().window_width(),
                0 < window,
        {
            let (tail, Tracked(tail_sample)) =
                self.tail_word().mp_sample_tail_bounded::<T, S>(Tracked(access), Tracked(view));
            let ghost v_tail = view@;
            let (epoch, Tracked(epoch_sample)) = self.epoch_word().mp_sample_epoch_bounded::<T, S>(
                Tracked(access), Tracked(&tail_sample), Ghost(tail), Tracked(view),
            );
            let ghost v_epoch = view@;
            proof {
                ThreadView::contains_trans(v_epoch, v_tail, tail_sample.evidence.observation().seen);
                ThreadView::contains_trans(v_epoch, v_tail, access.base_view());
            }
            let ghost mut limit: i64 = epoch;
            let tracked mut limit_sample = epoch_sample;
            if epoch == tail {
                let (head, Tracked(head_obs)) =
                    self.head_word().mp_observe_head_bounded::<T, S>(Tracked(access), Tracked(view));
                let ghost v_head = view@;
                proof {
                    ThreadView::contains_trans(v_head, v_epoch, tail_sample.evidence.observation().seen);
                    ThreadView::contains_trans(v_head, v_epoch, limit_sample.evidence.observation().seen);
                    ThreadView::contains_trans(v_head, v_epoch, access.base_view());
                }
                let used = mp_used(tail, head);
                if used >= window as u64 {
                    if used == window as u64 {
                        let Ghost(refusal) = QueueWord::mp_bounded_full_refusal::<T, S>(
                            Tracked(access), Tracked(tail_sample), Tracked(limit_sample),
                            Tracked(head_obs), Ghost((tail, head)), Tracked(&*view), Tracked(&*writer),
                        );
                        return (None, Tracked(None), Ghost(Some(refusal)), Tracked(pending_owned));
                    }
                    continue;
                }
                let next_epoch = head.wrapping_add(window);
                let (refresh, Tracked(new_ep)) = self.epoch_word().mp_renew_epoch_bounded::<T, S>(
                    epoch, next_epoch, Tracked(access),
                    Tracked(&tail_sample), Tracked(limit_sample), Tracked(head_obs),
                    Ghost(head), Tracked(view),
                );
                if let Err(_) = refresh {
                    continue;
                }
                proof {
                    limit = next_epoch;
                    limit_sample = new_ep.tracked_unwrap();
                    ThreadView::contains_trans(view@, v_head, tail_sample.evidence.observation().seen);
                    ThreadView::contains_trans(view@, v_head, access.base_view());
                }
            }
            let next_tail = tail.wrapping_add(INCREMENT);
            let tracked cur_owned = pending_owned.tracked_take();
            let (claimed, Tracked(claim_opt), Tracked(ret_opt)) =
                self.tail_word().mp_claim_bounded::<T, S>(
                    tail, next_tail, Tracked(access),
                    Tracked(tail_sample), Tracked(&limit_sample), Ghost(limit),
                    Tracked(writer), Tracked(cur_owned), Tracked(view),
                );
            if let Ok(_) = claimed {
                return (Some(tail), Tracked(claim_opt), Ghost(None), Tracked(None));
            }
            proof { pending_owned = ret_opt; }
        }
    }
}

impl<T, S: BoundedMpSlot<T>> Core<T, S> {
    /// Appends `item` to this bounded multi-producer core or returns it unchanged on refusal.
    ///
    /// # Safety
    /// The core must be used exclusively through multi-producer operations matching `access`.
    #[inline(always)]
    pub(in crate::queues) unsafe fn mp_offer_bounded(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(writer): Tracked<&mut QueueWrite>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpOfferOutcome<T>)
        requires
            access.matches_core(self),
            old(writer).id() == access.credential_id(), old(writer).ready(),
            owned.occurrence().value == item,
            old(writer).visible(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            old(writer).offered(final(writer), access.capacity(), out.1@),
            out.0.is_ok() == out.1@.is_some(),
            out.0.is_err() == out.2@.is_some(),
            out.0.is_err() == out.3@.is_some(),
            out.1@ matches Some(res) ==> owned.precedes(access.ledger_id(), res.before.tail() as int),
            out.1@ matches Some(res) ==> res.transfers(
                access.ledger_id(), access.queue_id(), access.capacity(), owned.occurrence(),
            ),
            out.2@ matches Some(refusal) ==> refusal.observes(
                access.ledger_id(), access.queue_id(), access.capacity(),
            ),
            out.0 matches Err(rejected) ==> rejected == item && out.3@.unwrap() == owned,
        opens_invariants any
        no_unwind
    {
        proof { access.expose_key(); }
        let (tail_opt, Tracked(claim_opt), Ghost(refusal_opt), Tracked(ret_opt)) =
            self.mp_claim_bounded_loop(Tracked(access), Tracked(writer), Tracked(owned), Tracked(view));
        let Some(tail) = tail_opt else {
            return (Err(item), Tracked(None), Ghost(refusal_opt), Tracked(ret_opt));
        };
        let tracked claim = claim_opt.tracked_unwrap();
        let ghost after_claim = view@;
        self.ring_config().slots_are_power_of_two();
        proof {
            self.index_matches_ticket(tail, claim.position);
            access.key().life_key.index_is_mod(claim.position);
            ThreadView::contains_trans(view@, access.base_view(), access.allocation_view());
        }
        // SAFETY: The bounded first chunk stays live for the duration of the slot borrow.
        let slot = unsafe {
            self.bounded_mp_tail_slot(tail, Ghost(access.binding()), Tracked(view))
        };
        proof {
            ThreadView::contains_trans(view@, after_claim, claim.slot_right.mark@.seen);
            ThreadView::contains_trans(view@, after_claim, claim.slot_right.mark@.granted);
            ThreadView::contains_trans(view@, after_claim, access.base_view());
            ThreadView::contains_trans(view@, after_claim, claim.vac_cell.thread_view());
            if let Some(state) = old(writer).progress() {
                ThreadView::contains_trans(after_claim, old(view)@, state.seen);
                ThreadView::contains_trans(view@, after_claim, state.seen);
            }
        }
        // SAFETY: `claim` owns exclusive publication custody for this vacant slot.
        let Tracked(reservation) = unsafe {
            slot.publish_bounded_mp(item, Tracked(access), Tracked(claim), Tracked(view), Tracked(writer))
        };
        (Ok(()), Tracked(Some(reservation)), Ghost(None), Tracked(None))
    }
}

impl<T> Core<T, TaggedSlot<T>> {
    /// Appends `item` to a tagged bounded multi-producer core opening only `access.namespace()`.
    ///
    /// # Safety
    /// The core must be used exclusively through multi-producer operations matching `access`.
    #[inline(always)]
    pub(in crate::queues) unsafe fn mp_offer_bounded_tagged(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(writer): Tracked<&mut QueueWrite>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpOfferOutcome<T>)
        requires
            access.matches_core(self),
            old(writer).id() == access.credential_id(), old(writer).ready(),
            owned.occurrence().value == item,
            old(writer).visible(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            old(writer).offered(final(writer), access.capacity(), out.1@),
            out.0.is_ok() == out.1@.is_some(),
            out.0.is_err() == out.2@.is_some(),
            out.0.is_err() == out.3@.is_some(),
            out.1@ matches Some(res) ==> owned.precedes(access.ledger_id(), res.before.tail() as int),
            out.1@ matches Some(res) ==> res.transfers(
                access.ledger_id(), access.queue_id(), access.capacity(), owned.occurrence(),
            ),
            out.2@ matches Some(refusal) ==> refusal.observes(
                access.ledger_id(), access.queue_id(), access.capacity(),
            ),
            out.0 matches Err(rejected) ==> rejected == item && out.3@.unwrap() == owned,
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let (tail_opt, Tracked(claim_opt), Ghost(refusal_opt), Tracked(ret_opt)) =
            self.mp_claim_bounded_loop(Tracked(access), Tracked(writer), Tracked(owned), Tracked(view));
        let Some(tail) = tail_opt else {
            return (Err(item), Tracked(None), Ghost(refusal_opt), Tracked(ret_opt));
        };
        let tracked claim = claim_opt.tracked_unwrap();
        let ghost after_claim = view@;
        self.ring_config().slots_are_power_of_two();
        proof {
            self.index_matches_ticket(tail, claim.position);
            access.key().life_key.index_is_mod(claim.position);
            ThreadView::contains_trans(view@, access.base_view(), access.allocation_view());
        }
        // SAFETY: The bounded first chunk stays live for the duration of the slot borrow.
        let slot = unsafe {
            self.bounded_mp_tail_slot(tail, Ghost(access.binding()), Tracked(view))
        };
        proof {
            ThreadView::contains_trans(view@, after_claim, claim.slot_right.mark@.seen);
            ThreadView::contains_trans(view@, after_claim, claim.slot_right.mark@.granted);
            ThreadView::contains_trans(view@, after_claim, access.base_view());
            ThreadView::contains_trans(view@, after_claim, claim.vac_cell.thread_view());
            if let Some(state) = old(writer).progress() {
                ThreadView::contains_trans(after_claim, old(view)@, state.seen);
                ThreadView::contains_trans(view@, after_claim, state.seen);
            }
        }
        // SAFETY: `claim` owns exclusive publication custody for this vacant tagged slot.
        let Tracked(res) = unsafe {
            slot.publish_bounded_mp_in(item, Tracked(access), Tracked(claim), Tracked(view), Tracked(writer))
        };
        (Ok(()), Tracked(Some(res)), Ghost(None), Tracked(None))
    }
}

} // verus!
