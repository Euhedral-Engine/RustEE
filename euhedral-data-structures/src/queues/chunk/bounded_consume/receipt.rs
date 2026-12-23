// verus: proven
//! Exact read, clearance, and Release evidence from a bounded poll.

use super::SlotStorage;
#[cfg(verus_keep_ghost)]
use super::{Core, PhysicalReader};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::ReceiverFront;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadSample;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::PollReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

mod compact;
mod tagged;
#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod types;
#[cfg(verus_keep_ghost)]
use types::BoundedPollRead;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use types::ObservedItem;

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) use compact::{compact_offer, retain_compact_enqueue};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use compact::{
    compact_peek_agrees_with_enqueue, compact_poll_reload, compact_registry_matches_core,
    compact_reload_matches,
};
#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) use tagged::retain_tagged_enqueue;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use tagged::tagged_poll_observes_full;

verus! {

pub(super) type ConsumeOutcome<T, S> = (Option<T>, Tracked<<S as BoundedRead<T>>::Evidence>);

pub(super) open spec fn poll_observation<P, V, R>(events: PollReceipt<P, V, R>, head: HeadSample) -> BoundedPollRead<V> {
    BoundedPollRead { head, slot: events.front, consumed: if events.consumed.is_some() {
        let hit = events.consumed.unwrap();
        Some((hit.clear, hit.head))
    } else {
        None
    } }
}

pub(in crate::queues) trait BoundedRead<T>: SlotStorage<T> {
    type Word;
    type Evidence;
    type EnqueueEvidence;

    spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool;

    spec fn reader_key(core: &Core<T, Self>) -> BoundedKey;

    spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<Self::Word>;

    spec fn registry(core: &Core<T, Self>) -> Option<InstanceId>;

    spec fn enqueued(evidence: Self::EnqueueEvidence) -> ObservedItem<T, Self::Word>;

    spec fn claimed(evidence: Self::Evidence) -> Option<ObservedItem<T, Self::Word>>;

    proof fn agree_with_enqueue(tracked poll: &Self::Evidence, tracked enqueue: &Self::EnqueueEvidence)
        requires
            Self::claimed(*poll) matches Some(claim) && {
                &&& claim.registry == Self::enqueued(*enqueue).registry
                &&& claim.ticket == Self::enqueued(*enqueue).ticket
            },
        ensures Self::claimed(*poll) == Some(Self::enqueued(*enqueue));

    spec fn vacancy() -> Self::Word;

    spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool;

    /// A held front of this reader that the next poll consumes: it is the exact front the reader
    /// has claimed and it is visible to the polling thread. No front of a storage without
    /// a peek is ready.
    spec fn held_ready(core: &Core<T, Self>, front: ReceiverFront<Self>, reader: PhysicalReader, view: ThreadView) -> bool;

    /// The item the poll returns when it consumes the held front.
    spec fn held_item(front: ReceiverFront<Self>) -> Option<T>;
}

// All effects on the reader are accounted for by the native front observation and,
// on success only, by the EMPTY store and the following head Release.
pub(in crate::queues) open spec fn bounded_poll_completed<T, S: BoundedRead<T>>(
    core: &Core<T, S>, prior: ReaderProgress, after: ReaderProgress, result: Option<T>,
    evidence: S::Evidence, before: ThreadView, seen: ThreadView,
) -> bool {
    let observed = S::observation(evidence);
    let front = observed.slot;
    let cells = S::reader_key(core).cells;
    &&& front.index < cells.len() &&& front.index as int == prior.ticket % cells.len() as int
    &&& observed.head.at(core.head_counter().loc(), prior.ticket, before, front.before)
    &&& front.at(cells[front.index as int], prior.ticket, front.index, S::vacancy(), observed.head.after, front.after)
    &&& front.follows_vacancy_floor(prior.seen)
    &&& seen.contains(before)
    &&& result.is_none() == front.publication.is_none()
    &&& result.is_none() == observed.consumed.is_none()
    &&& result.is_none() == S::claimed(evidence).is_none()
    &&& S::result_matches(core, result, evidence)
    &&& if result.is_none() {
        &&& after == prior
        &&& front.after == seen
    } else {
        let (clear, release) = observed.consumed.unwrap();
        let claim = S::claimed(evidence).unwrap();
        &&& Some(claim.registry) == S::registry(core)
        &&& claim.ticket == front.ticket &&& claim.cell == front.point.loc()
        &&& claim.message == front.publication.unwrap()
        &&& claim.item == result.unwrap()
        &&& after == (ReaderProgress { ticket: prior.ticket + 1, published: prior.published + 1, seen, ..prior })
        &&& clear.empties(front, S::vacancy())
        &&& release.advances(observed.head, clear.after, seen)
    }
}

pub(super) open spec fn claims_publication<P, V, R>(
    registry: Option<vstd::tokens::InstanceId>, events: PollReceipt<P, V, R>,
    claim: Option<ClaimedPublication<P, V>>,
) -> bool {
    &&& claim.is_some() == events.consumed.is_some()
    &&& claim matches Some(taken) ==> {
        let front = events.front;
        &&& Some(taken.registry()) == registry
        &&& taken.record().ticket == front.ticket
        &&& taken.record().cell == front.point.loc()
        &&& taken.record().message == front.publication.unwrap()
        &&& taken.record().payload == events.consumed.unwrap().publication
    }
}

} // verus!
