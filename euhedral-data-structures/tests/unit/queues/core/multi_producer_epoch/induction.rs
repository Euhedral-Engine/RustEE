// verus: proven
//! Native epoch writes supply the facts needed to keep an outstanding renewal valid.

use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::{
    HeadRight, MpEpochHistory, MpQueueWords, ResizeClaim, TicketEvidence,
};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(
    with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(point): Tracked<&mut AtomicPointsTo<i64>>,
        Tracked(history): Tracked<&mut MpEpochHistory>,
        Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(delayed): Ghost<TicketEvidence>, Ghost(delayed_seen): Ghost<ThreadView>,
        Ghost(delayed_grant): Ghost<int>
    requires
        word.loc() == old(point).loc(), word.loc() == old(claim).sample().epoch,
        old(history).valid(*old(point)), old(history).sees_install(*old(point), old(view)@),
        old(history).positions()[old(claim).sample().epoch_stamp] == old(claim).sample().logical_tail,
        old(history).positions()[old(history).tip()] <= old(claim).sample().logical_tail + window,
        old(claim).frozen(*tail, old(view)@),
        old(claim).installed().is_none(), old(claim).linked().is_none(),
        ticket == old(claim).sample().ticket, window == old(claim).sample().window,
        0 < window, represents(ticket, old(claim).sample().logical_tail),
        old(point).hist().get_value(old(claim).sample().epoch_stamp) == Some(ticket),
        old(point).get_timestamp(old(view)@) matches Some(seen) && old(claim).sample().epoch_stamp <= seen,
        delayed.recorded(*old(point), delayed_seen),
        old(history).renewal_fits(*old(point), delayed_seen, delayed.observation().ticket, delayed_grant),
        delayed_grant <= old(history).positions()[old(history).tip()],
    ensures
        delayed.recorded(*final(point), delayed_seen),
        final(history).renewal_fits(*final(point), delayed_seen, delayed.observation().ticket, delayed_grant),
        delayed_grant <= final(history).positions()[final(history).tip()],
    opens_invariants none
    no_unwind
)]
fn a_native_install_keeps_an_outstanding_renewal(word: &QueueWord, ticket: i64, window: i64) {
    proof_decl! {
        let ghost previous = *point;
        let ghost progress = *history;
    }
    {
        proof_with! { Tracked(claim), Tracked(point), Tracked(history), Tracked(tail), Tracked(view) => _ }
        word.mp_install_epoch(ticket, window);
    }
    proof! {
        history.preserve_renewal_after_install(progress, previous, *point, claim, delayed, delayed_seen, delayed_grant);
    }
}

#[verus_verify]
#[verus_spec(outcome =>
    with Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>, Tracked(history): Tracked<&mut MpEpochHistory>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
        Ghost(head_read): Ghost<TicketEvidence>, Ghost(head_right): Ghost<HeadRight>,
        Ghost(words): Ghost<MpQueueWords>, Ghost(positions): Ghost<(int, int)>,
        Ghost(delayed): Ghost<TicketEvidence>, Ghost(delayed_seen): Ghost<ThreadView>,
        Ghost(delayed_grant): Ghost<int>
    requires
        word.loc() == old(epoch).loc(), word.loc() == words.epoch(),
        old(history).valid(*old(epoch)),
        tail_read.observation().word == words.tail(), head_right.word().loc() == words.head(),
        epoch_read.recorded(*old(epoch), old(view)@),
        head_right.valid(), head_read.recorded(head_right.word(), old(view)@),
        old(view)@.contains(tail_read.observation().seen),
        current == epoch_read.observation().ticket == tail_read.observation().ticket,
        head == head_read.observation().ticket,
        0 < window, window == words.window(),
        represents(current, positions.0), represents(head, positions.1),
        unsigned_ticket_distance(current, head) < window as u64,
        head_right.positions()[head_read.observation().stamp] == positions.1,
        old(history).positions()[epoch_read.observation().stamp] == positions.0,
        old(history).before_recurrence(epoch_read.observation().stamp),
        forall |read: nat| #[trigger] old(epoch).hist().get_value(read) == Some(current)
            && (old(epoch).get_timestamp(old(view)@) matches Some(floor) && floor <= read)
            && !old(epoch).hist().contains_timestamp(read + 1)
            ==> 0 <= positions.0 - positions.1 < TICKET_PERIOD,
        old(history).renewal_fits(*old(epoch), old(view)@, current, positions.1 + window),
        delayed.recorded(*old(epoch), delayed_seen),
        old(history).renewal_fits(*old(epoch), delayed_seen, delayed.observation().ticket, delayed_grant),
        delayed_grant <= old(history).positions()[old(history).tip()],
    ensures
        outcome.1.is_err() || final(history).before_recurrence(delayed.observation().stamp) ==> {
            &&& delayed.recorded(*final(epoch), delayed_seen)
            &&& final(history).renewal_fits(*final(epoch), delayed_seen, delayed.observation().ticket, delayed_grant)
            &&& delayed_grant <= final(history).positions()[final(history).tip()]
        },
    opens_invariants none
    no_unwind
)]
fn a_native_competing_renewal_keeps_an_outstanding_renewal(
    word: &QueueWord,
    current: i64,
    head: i64,
    window: i64,
) -> (i64, Result<i64, i64>) {
    proof_decl! {
        let ghost previous = *epoch;
        let ghost progress = *history;
        let ghost event;
    }
    let result = {
        proof_with! { Tracked(epoch), Tracked(history), Tracked(view),
        Ghost(tail_read), Ghost(epoch_read), Ghost(head_read), Ghost(head_right), Ghost(words),
        Ghost(positions) => (_, Ghost(event)) }
        word.mp_renew_epoch(current, head, window)
    };
    proof! {
        if result.1.is_ok() && history.before_recurrence(delayed.observation().stamp) {
            history.preserve_renewal_after_competing_cas(
                progress, previous, *epoch, delayed, delayed_seen, event, positions.1 + window, delayed_grant,
            );
        }
    }
    result
}
