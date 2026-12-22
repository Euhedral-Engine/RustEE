// verus: proven
//! Exact read, clearance, and Release evidence from a bounded poll.

use super::SlotStorage;
#[cfg(verus_keep_ghost)]
use super::{Core, PhysicalReader};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadSample;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::BoundedKey;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontRead;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::{HeadRelease, PollReceipt, SlotClear};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

mod compact;
mod tagged;

verus! {

pub(super) type ConsumeOutcome<T, S> = (Option<T>, Tracked<<S as BoundedRead<T>>::Evidence>);

#[cfg(verus_keep_ghost)]
pub(in crate::queues) ghost struct BoundedPollRead<V> {
    pub head: HeadSample,
    pub slot: FrontRead<V>,
    pub consumed: Option<(SlotClear<V>, HeadRelease)>,
}

#[cfg(verus_keep_ghost)]
impl<P, V, R> PollReceipt<P, V, R> {
    pub(super) open spec fn observation(self, head: HeadSample) -> BoundedPollRead<V> {
        BoundedPollRead { head, slot: self.front, consumed: if self.consumed.is_some() {
            let hit = self.consumed.unwrap();
            Some((hit.clear, hit.head))
        } else {
            None
        } }
    }
}

pub(in crate::queues) trait BoundedRead<T>: SlotStorage<T> {
    type Word;
    type Evidence;

    spec fn matches_reader(core: &Core<T, Self>, reader: PhysicalReader) -> bool;

    spec fn reader_key(core: &Core<T, Self>) -> BoundedKey;

    spec fn observation(evidence: Self::Evidence) -> BoundedPollRead<Self::Word>;

    spec fn vacancy() -> Self::Word;

    spec fn result_matches(core: &Core<T, Self>, item: Option<T>, evidence: Self::Evidence) -> bool;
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
    &&& S::result_matches(core, result, evidence)
    &&& if result.is_none() {
        &&& after == prior
        &&& front.after == seen
    } else {
        let (clear, release) = observed.consumed.unwrap();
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
