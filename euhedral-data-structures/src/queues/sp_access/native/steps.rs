// verus: proven
//! Producer-loop steps: one native call with the lemmas that belong to it, stated over the
//! closed producer state so the loop does not repeat the native postcondition.

use super::QueueWord;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    HeadRight, MpEpochHistory, MpQueueWords, MpTailHistory, TicketEvidence, TicketObservation,
    producer_state, producer_state_valid, renewal_won, state_later, tail_loaded,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::TICKET_PERIOD;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::UpdateData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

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

    /// Renew the epoch from a sampled head: the state holds with the renewed epoch history on
    /// a win, and with the later view on a loss. The renewal must fit above every later
    /// epoch write (`renewal_fits`); that is the caller's one open premise.
    #[inline(always)]
    #[allow(dead_code, reason = "called by the producer loop once it is ported")]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&MpTailHistory>, Tracked(epochs): Tracked<&mut MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(head_read): Ghost<TicketEvidence>, Ghost(words): Ghost<MpQueueWords>,
            Ghost(window): Ghost<int>
            -> renewed: (Ghost<Option<TicketEvidence>>, Ghost<UpdateData>)
        requires
            self.loc() == old(epoch).loc(), self.loc() == words.epoch(),
            producer_state(*progress, *tail, *old(epochs), *old(epoch), *head, window, old(view)@),
            tail_read.observation().word == words.tail(), head.word().loc() == words.head(),
            epoch_read.recorded(*old(epoch), old(view)@),
            head_read.recorded(head.word(), old(view)@),
            head.positions().contains_key(head_read.observation().stamp),
            old(view)@.contains(tail_read.observation().seen),
            current == epoch_read.observation().ticket == tail_read.observation().ticket,
            head_ticket == head_read.observation().ticket,
            0 < window < TICKET_PERIOD, window % 2 == 0, window == words.window(),
            window_ticket == window,
            represents(current, old(epochs).positions()[epoch_read.observation().stamp]),
            represents(head_ticket, head.positions()[head_read.observation().stamp]),
            unsigned_ticket_distance(current, head_ticket) < window as u64,
            old(epochs).before_recurrence(epoch_read.observation().stamp),
            forall |read: nat| #[trigger] old(epoch).hist().get_value(read) == Some(current)
                && (old(epoch).get_timestamp(old(view)@) matches Some(floor) && floor <= read)
                && !old(epoch).hist().contains_timestamp(read + 1)
                ==> 0 <= old(epochs).positions()[epoch_read.observation().stamp]
                    - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
            old(epochs).renewal_fits(*old(epoch), old(view)@, current,
                head.positions()[head_read.observation().stamp] + window),
        ensures
            final(view)@.contains(old(view)@),
            renewed.0@.is_some() == result.1.is_ok(),
            result.1.is_ok() ==> {
                &&& result.1 == Ok::<i64, i64>(current)
                &&& result.0 == wrapping_add(head_ticket, window_ticket)
                &&& renewed.0@.unwrap().recorded(*final(epoch), final(view)@)
                &&& renewed.0@.unwrap().observation().ticket == result.0
                &&& renewed.0@.unwrap().observation().word == words.epoch()
                &&& producer_state(*progress, *tail, *final(epochs), *final(epoch), *head,
                    window, final(view)@)
            },
            result.1.is_err() ==> producer_state(*progress, *tail, *final(epochs),
                *final(epoch), *head, window, final(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_renew(
        &self,
        current: i64,
        head_ticket: i64,
        window_ticket: i64,
    ) -> (i64, Result<i64, i64>) {
        proof_decl! {
            let ghost positions = (epochs.positions()[epoch_read.observation().stamp],
                head.positions()[head_read.observation().stamp]);
            let ghost before = view@;
            let ghost epochs_before = *epochs;
            let ghost epoch_before = *epoch;
            let ghost renewal;
            let ghost event;
            producer_state_valid(*progress, *tail, *epochs, *epoch, *head, window, before);
        }
        let (next, result) = {
            proof_with! { Tracked(&mut *epoch), Tracked(&mut *epochs), Tracked(&mut *view),
            Ghost(tail_read), Ghost(epoch_read), Ghost(head_read), Ghost(*head), Ghost(words),
            Ghost(positions) => (Ghost(renewal), Ghost(event)) }
            self.mp_renew_epoch(current, head_ticket, window_ticket)
        };
        proof! {
            if result.is_ok() {
                renewal_won(*progress, *tail, epochs_before, epoch_before, *head, window, *epochs,
                    *epoch, before, view@, current, next, event, head_read, renewal.unwrap());
            } else {
                state_later(*progress, *tail, epochs_before, epoch_before, *head, window, before,
                    view@);
            }
        }
        proof_with! { |= (Ghost(renewal), Ghost(event)) }
        (next, result)
    }
}
