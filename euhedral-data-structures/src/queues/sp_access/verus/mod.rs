// verus: proven
//! Checked queue access state, partitioned by role and atomic history.

pub(in crate::queues) mod consumer;
mod entry;
mod history;
pub(in crate::queues) mod multi_producer;
mod single_producer;
mod specifications;

pub(in crate::queues) use consumer::{
    BoundaryHead, ConsumerPosition, HeadCursor, HeadFloor, HeadParts, HeadRight, HeadSample,
    SizeWord, latest_position, reads_position,
};
pub use consumer::{IdleSize, MpFillWindow, SizeObservation};
pub(in crate::queues) use entry::{
    EntryCache, EntryParts, EntryPublication, EntryRight, EntryWrite,
};
pub(in crate::queues) use history::{
    MpEpochHistory, MpTailHistory, TicketEvidence, TicketObservation, no_ticket_gaps, same_ticket,
};
pub(in crate::queues) use multi_producer::{
    ChunkGenerations, MpQueueWords, ResizeClaim, ResizeSample, TailReservation, claim_keeps,
    claim_ticket_unfrozen, claim_won, coherent, distinct_tickets_differ_in_position,
    epoch_append_keeps, epoch_load_before_recurrence, epoch_loaded, epoch_no_wrap,
    epoch_no_wrap_later, epoch_no_wrap_latest, epoch_position_bound, epoch_tip_bound, finish_won,
    freeze_ticket_frozen, freeze_won, head_append_keeps, head_covered,
    head_covered_after_tail_write, head_covered_initial, head_loaded, head_no_wrap, install_won,
    producer_state, producer_state_valid, read_credit, renewal_above_tail, renewal_distance,
    renewal_premises, renewal_won, seen_by, state_later, tail_load_before_recurrence, tail_loaded,
    tail_no_wrap, tail_no_wrap_later, tail_no_wrap_latest,
};
pub(in crate::queues) use single_producer::{
    CreditRenewal, ProducerParts, ProducerPositions, ProducerTickets,
};

pub(super) use consumer::{consumer_fields, head_fields};
pub(super) use entry::{cache_fields, marker_fields};
pub(super) use history::ticket_observation;
pub(super) use multi_producer::{resize_fields, tail_reservation};
pub(super) use single_producer::ticket_fields;
