// verus: trusted
//! Per-observation counter-cycle bounds for multi-producer queue operations.
//!
//! Each axiom states one owner-approved per-observation condition documented in
//! `proofs/queues/counter-limits.md` at the exact atomic use site: never a
//! lifetime operation cap and never a view-floor quantification.

use super::consumer::HeadRight;
use super::history::{MpEpochHistory, MpTailHistory, TicketEvidence};
use crate::queues::verus::sp_credit::TICKET_PERIOD;
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

/// From the tail write this producer actually observed until the dependent CAS,
/// the tail counter has advanced by less than one full `2^64` counter cycle.
pub(in crate::queues) axiom fn observed_tail_before_recurrence(
    tails: MpTailHistory,
    tail: AtomicPointsTo<i64>,
    tail_read: TicketEvidence,
    seen: ThreadView,
)
    requires
        tails.valid(tail),
        tail_read.recorded(tail, seen),
        tails.positions().contains_key(tail_read.observation().stamp),
    ensures
        tails.before_recurrence(tail_read.observation().stamp),
;

/// From the epoch write this producer actually observed until the dependent
/// renewal CAS, the epoch counter has advanced by less than one full `2^64`
/// counter cycle.
pub(in crate::queues) axiom fn observed_epoch_before_recurrence(
    epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>,
    epoch_read: TicketEvidence,
    seen: ThreadView,
)
    requires
        epochs.valid(epoch),
        epoch_read.recorded(epoch, seen),
        epochs.positions().contains_key(epoch_read.observation().stamp),
    ensures
        epochs.before_recurrence(epoch_read.observation().stamp),
;

/// At a successful epoch renewal, the matching epoch write `read` is less than
/// one full counter cycle ahead of the head write this producer observed. The
/// lower bound `0 <= E - H` is proved from `head_covered` and `coherent`.
pub(in crate::queues) axiom fn observed_renewal_head_distance(
    epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>,
    head: HeadRight,
    current: i64,
    read: nat,
    head_read: TicketEvidence,
    seen: ThreadView,
)
    requires
        epochs.valid(epoch),
        head.valid(),
        epoch.hist().get_value(read) == Some(current),
        epoch.get_timestamp(seen) matches Some(floor) && floor <= read,
        !epoch.hist().contains_timestamp(read + 1),
        epochs.positions().contains_key(read),
        head_read.recorded(head.word(), seen),
        head.positions().contains_key(head_read.observation().stamp),
    ensures
        epochs.positions()[read] - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
;

/// At a bounded full refusal where the observed tail and epoch bits match and
/// the unsigned distance from the observed head equals `window`, the observed
/// head is less than `TICKET_PERIOD - window` ahead of the observed tail, and
/// the observed epoch is less than one full cycle ahead of the observed tail.
pub(in crate::queues) axiom fn observed_bounded_refusal_distance(
    tails: MpTailHistory,
    tail: AtomicPointsTo<i64>,
    epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>,
    head: HeadRight,
    window: int,
    tail_read: TicketEvidence,
    epoch_read: TicketEvidence,
    head_read: TicketEvidence,
    seen: ThreadView,
)
    requires
        tails.valid(tail),
        epochs.valid(epoch),
        head.valid(),
        0 < window < TICKET_PERIOD,
        tail_read.recorded(tail, seen),
        epoch_read.recorded(epoch, seen),
        head_read.recorded(head.word(), seen),
        tails.positions().contains_key(tail_read.observation().stamp),
        epochs.positions().contains_key(epoch_read.observation().stamp),
        head.positions().contains_key(head_read.observation().stamp),
        tail_read.observation().ticket == epoch_read.observation().ticket,
        unsigned_ticket_distance(
            tail_read.observation().ticket,
            head_read.observation().ticket,
        ) == window as u64,
    ensures
        head.positions()[head_read.observation().stamp]
            - tails.positions()[tail_read.observation().stamp] < TICKET_PERIOD - window,
        epochs.positions()[epoch_read.observation().stamp]
            - tails.positions()[tail_read.observation().stamp] < TICKET_PERIOD,
;

} // verus!
