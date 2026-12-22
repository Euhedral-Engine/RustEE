// verus: proven
//! Publication receipts distinguish logical tickets sharing a physical slot.

use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::publication_registry::{
    Publication, PublicationRegistry, StoredPublication, claim_publication, empty_registry,
    record_publication,
};
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

proof fn requires_objective<T: Objective>() {}

proof fn publication_storage_can_live_in_the_shared_invariant() {
    requires_objective::<PublicationRegistry>();
    requires_objective::<Map<int, StoredPublication<u64, *mut u8>>>();
}

proof fn a_reused_queue_slot_has_distinct_ticket_receipts(
    slot: CellId, raw: *mut u8, first: u64, next: u64, view: ThreadView,
)
    requires first != next,
{
    let tracked (instance, mut registry) = empty_registry();
    let ghost before = Publication {
        ticket: 0, cell: slot, payload: first,
        message: FrontMessage { stamp: 1, word: raw, message: view },
    };
    let ghost after = Publication {
        ticket: 1, cell: slot, payload: next,
        message: FrontMessage { stamp: 3, word: raw, message: view },
    };
    let tracked (first_stored, first_offer) = record_publication(&instance, &mut registry, before);
    let tracked (next_stored, next_offer) = record_publication(&instance, &mut registry, after);
    let tracked first_poll = claim_publication(first_stored, instance.id(), before);
    let tracked next_poll = claim_publication(next_stored, instance.id(), after);
    first_poll.agrees_with(&first_offer);
    next_poll.agrees_with(&next_offer);
    assert(first_poll.record().payload == first);
    assert(next_poll.record().payload == next);
    assert(first_poll.record().message.stamp < next_poll.record().message.stamp);
    assert(first_poll.record().cell == next_poll.record().cell);
    assert(first_poll.record().message.word == next_poll.record().message.word);
}

} // verus!
