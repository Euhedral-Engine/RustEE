// verus: proven
//! Checked queue access state, partitioned by role and atomic history.

mod consumer;
mod entry;
mod history;
mod multi_producer;
mod single_producer;

pub(in crate::queues) use consumer::{
    BoundaryHead, ConsumerPosition, HeadCursor, HeadFloor, HeadParts, HeadRight, HeadSample,
};
pub(in crate::queues) use entry::{EntryCache, EntryPublication, EntryRight, EntryWrite};
pub(in crate::queues) use history::{
    MpEpochHistory, MpTailHistory, TicketEvidence, TicketObservation, no_ticket_gaps, same_ticket,
};
pub(in crate::queues) use multi_producer::{
    ChunkGenerations, MpQueueWords, ResizeClaim, ResizeSample, TailReservation,
    claim_keeps, coherent, distinct_tickets_differ_in_position, epoch_append_keeps, read_credit,
    epoch_load_before_recurrence, epoch_no_wrap, epoch_no_wrap_later, epoch_no_wrap_latest,
    tail_load_before_recurrence, tail_no_wrap, tail_no_wrap_later, tail_no_wrap_latest,
};
pub(in crate::queues) use single_producer::{
    CreditRenewal, ProducerParts, ProducerPositions, ProducerTickets,
};

pub(super) use consumer::{consumer_fields, head_fields};
pub(super) use entry::{cache_fields, marker_fields};
pub(super) use history::ticket_observation;
pub(super) use multi_producer::{resize_fields, tail_reservation};
pub(super) use single_producer::ticket_fields;
