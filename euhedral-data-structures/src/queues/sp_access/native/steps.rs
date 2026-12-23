// verus: proven
//! Producer-loop steps: one native call with the lemmas that belong to it, stated over the
//! closed producer state so the loop does not repeat the native postcondition.

use super::QueueWord;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    HeadRight, MpEpochHistory, MpTailHistory, TicketEvidence, producer_state, producer_state_valid,
    tail_loaded,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
impl QueueWord {
    /// Load the tail word: the state still holds, and the loaded stamp is within one period
    /// of the tip.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(value =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<int>
            -> read: Ghost<TicketEvidence>
        requires
            self.loc() == tail.loc(),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            producer_state(*progress, *tail, *epochs, *epoch, *head, window, final(view)@),
            read@.recorded(*tail, final(view)@),
            read@.observation().ticket == value,
            progress.before_recurrence(read@.observation().stamp),
            progress.positions().contains_key(read@.observation().stamp),
            represents(value, progress.positions()[read@.observation().stamp]),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_load_tail(&self) -> i64 {
        proof_decl! {
            let ghost before = view@;
            let ghost evidence;
            let ghost load;
        }
        let value = {
            proof_with! { Tracked(&*tail), Tracked(&mut *view) => (Ghost(evidence), Ghost(load)) }
            self.mp_observe()
        };
        proof! {
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
            progress.represents_observed(*tail, evidence, view@);
            progress.positions_cover(*tail);
            tail_loaded(*progress, *tail, *epochs, *epoch, *head, window, before, view@, evidence);
        }
        proof_with! { |= Ghost(evidence) }
        value
    }
}
