// verus: proven
//! Which publication an acquire at the FIFO head can observe.

pub(in crate::queues) mod poll;

use crate::queues::sp_access::verus::HeadSample;
use crate::queues::verus::bounded_spsc::BoundedKey;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_insert_history,
    store_relaxed, store_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub ghost struct FrontMessage<V> {
    pub(in crate::queues) stamp: nat,
    pub(in crate::queues) word: V,
    pub(in crate::queues) message: ThreadView,
}

pub(in crate::queues) ghost struct BoundedFrontRead<V> {
    pub head: HeadSample,
    pub slot: FrontRead<V>,
}

impl<V> BoundedFrontRead<V> {
    pub(in crate::queues) open spec fn at(
        self, key: BoundedKey, ticket: int, vacancy: V, floor: ThreadView,
        before: ThreadView, after: ThreadView,
    ) -> bool {
        let index = self.slot.index;
        &&& self.head.at(key.head, ticket, before, self.slot.before)
        &&& index < key.cells.len()
        &&& index as int == ticket % key.cells.len() as int
        &&& self.slot.at(key.cells[index as int], ticket, index, vacancy, self.head.after, after)
        &&& self.slot.follows_vacancy_floor(floor)
    }
}

/// A single Acquire, tied to its selected physical cell and logical ticket.
pub(in crate::queues) ghost struct FrontRead<V> {
    pub point: AtomicPointsTo<V>,
    pub ticket: int,
    pub index: usize,
    pub word: V,
    pub before: ThreadView,
    pub after: ThreadView,
    pub read: LoadData,
    pub empty: nat,
    pub current: Option<FrontMessage<V>>,
    pub publication: Option<FrontMessage<V>>,
}

impl<V> FrontRead<V> {
    /// The previous vacancy is already covered by the reader's progress.
    pub(in crate::queues) open spec fn follows_vacancy_floor(self, reader_seen: ThreadView) -> bool {
        self.point.get_timestamp(reader_seen) matches Some(stamp) && self.empty <= stamp
    }

    pub(in crate::queues) open spec fn at(
        self, cell: vstd::cell::CellId, ticket: int, index: usize,
        vacancy: V, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.point.loc() == cell
        &&& self.ticket == ticket &&& self.index == index
        &&& self.before == before &&& self.after == after
        &&& self.read.order == Ordering::Acquire
        &&& load_acquire(self.point, before, after, self.word, self.read.timestamp, self.read.message_view)
        &&& front_history(self.point, self.empty, vacancy, self.current)
        &&& if self.publication.is_none() {
            self.word == vacancy && self.read.timestamp == self.empty
        } else {
            let full = self.publication.unwrap();
            &&& self.current == Some(full)
            &&& self.word == full.word &&& self.word != vacancy
            &&& self.empty < self.read.timestamp
            &&& self.read.timestamp == full.stamp &&& self.read.message_view == full.message
            &&& after.contains(full.message)
            &&& self.point.covers_writes(full.stamp, after)
        }
    }
}

/// A receiving view that covers the publication cannot read an older vacancy.
pub(in crate::queues) proof fn read_after_publication<V>(
    event: FrontRead<V>, vacancy: V, published_before: AtomicPointsTo<V>,
    published_after: AtomicPointsTo<V>, publishing_view: ThreadView, release: StoreData,
    reader_seen: ThreadView,
)
    requires
        event.at(published_after.loc(), event.ticket, event.index, vacancy, event.before, event.after),
        event.follows_vacancy_floor(reader_seen),
        published_before.loc() == published_after.loc(),
        publishing_view.contains(reader_seen), event.before.contains(release.message_view),
        store_timestamp_in_view(published_before, published_after, publishing_view,
            release.message_view, release.message_view, release.timestamp),
    ensures
        event.publication.is_some(),
        release.timestamp <= event.read.timestamp,
{
    event.point.get_timestamp_loc(published_before, reader_seen);
    published_before.get_timestamp_monotonic(publishing_view, reader_seen);
    event.point.get_timestamp_loc(published_after, release.message_view);
    event.point.get_timestamp_monotonic(event.before, release.message_view);
    assert(event.empty < release.timestamp <= event.read.timestamp);
}

pub(in crate::queues) open spec fn front_history<V>(
    point: AtomicPointsTo<V>, empty: nat, vacancy: V, published: Option<FrontMessage<V>>,
) -> bool {
    &&& point.hist().get_value(empty) == Some(vacancy)
    &&& match published {
        None => point.hist().is_max_timestamp(empty),
        Some(full) => {
            &&& empty < full.stamp
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& point.writer_view(full.stamp) == full.message
            &&& point.get_timestamp(full.message) matches Some(s) && full.stamp <= s
            &&& forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                && empty < stamp ==> stamp == full.stamp
        },
    }
}

/// The earlier consumer handoff covers the vacancy. The front acquire adds the publication.
pub(in crate::queues) proof fn visible_front<V>(
    point: AtomicPointsTo<V>, empty: nat, vacancy: V, message: FrontMessage<V>,
    floor: ThreadView, seen: ThreadView,
)
    requires
        front_history(point, empty, vacancy, Some(message)),
        point.covers_writes(empty, floor),
        seen.contains(floor), seen.contains(message.message),
    ensures point.covers_writes(message.stamp, seen),
{
    point.covers_next(empty, floor, message.stamp, seen);
}

/// The next reader inherits the entire view after the relaxed clear through the handoff.
pub(in crate::queues) proof fn clear_visible_front<V>(
    prior: AtomicPointsTo<V>, next: AtomicPointsTo<V>, empty: nat, vacancy: V, message: FrontMessage<V>,
    floor: ThreadView, start: ThreadView, after: ThreadView, clear: StoreData,
)
    requires
        front_history(prior, empty, vacancy, Some(message)),
        prior.covers_writes(empty, floor),
        start.contains(floor), start.contains(message.message),
        store_relaxed(
            prior, next, start, after, vacancy, clear.timestamp, clear.message_view),
        next.hist().is_max_timestamp(clear.timestamp),
    ensures next.covers_writes(clear.timestamp, after),
{
    visible_front(prior, empty, vacancy, message, floor, start);
    assert(next.hist().contains_timestamp(message.stamp));
    assert(message.stamp < clear.timestamp);
    prior.covers_retirement(next, message.stamp, start, after, vacancy, clear.timestamp, clear.message_view);
}

/// The currently selected cell may still yield the preceding EMPTY.
pub(in crate::queues) proof fn classify_acquire<V>(
    point: AtomicPointsTo<V>, start: ThreadView, after: ThreadView, empty: nat, vacancy: V,
    published: Option<FrontMessage<V>>, observed: V, read: LoadData,
)
    requires
        front_history(point, empty, vacancy, published),
        point.get_timestamp(start) matches Some(stamp) && empty <= stamp,
        read.order == Ordering::Acquire,
        load_acquire(point, start, after, observed, read.timestamp, read.message_view),
    ensures
        read.timestamp == empty ==> observed == vacancy,
        read.timestamp != empty ==> (published matches Some(full)
            && read.timestamp == full.stamp && observed == full.word
            && read.message_view == full.message && after.contains(full.message)),
{
    assert(point.hist().contains_timestamp(read.timestamp));
    assert(empty <= read.timestamp);
    if read.timestamp != empty {
        match published {
            None => {
                assert(read.timestamp <= empty);
                assert(false);
            },
            Some(full) => {
                assert(point.hist().contains_timestamp(read.timestamp) && empty < read.timestamp);
                assert(read.timestamp == full.stamp);
            },
        }
    }
}

/// A repeated Acquire at a retained front sees the original publication.
pub(in crate::queues) proof fn record_front_reacquire<V>(
    prior: FrontRead<V>, vacancy: V, before: ThreadView, after: ThreadView, word: V, read: LoadData,
) -> (next: FrontRead<V>)
    requires
        prior.at(prior.point.loc(), prior.ticket, prior.index, vacancy, prior.before, prior.after),
        prior.publication.is_some(),
        before.contains(prior.after),
        read.order == Ordering::Acquire,
        load_acquire(prior.point, before, after, word, read.timestamp, read.message_view),
    ensures
        next.at(prior.point.loc(), prior.ticket, prior.index, vacancy, before, after),
        next.point == prior.point,
        next.empty == prior.empty,
        next.publication == prior.publication,
        next.word == word,
        word == prior.word,
        next.read == read,
        read.timestamp == prior.read.timestamp,
        read.message_view == prior.read.message_view,
{
    let full = prior.publication.unwrap();
    prior.point.get_timestamp_monotonic(before, prior.after);
    assert(prior.point.get_timestamp(prior.after).unwrap() >= full.stamp);
    assert(full.stamp <= read.timestamp);
    assert(prior.point.hist().contains_timestamp(read.timestamp));
    assert(read.timestamp <= full.stamp);
    ThreadView::contains_trans(after, before, prior.after);
    prior.point.covers_later(full.stamp, prior.after, after);
    FrontRead { before, after, word, read, ..prior }
}

pub(in crate::queues) proof fn record_publication<V>(
    prior: AtomicPointsTo<V>, after: AtomicPointsTo<V>, empty: nat, vacancy: V, full: FrontMessage<V>,
)
    requires
        front_history(prior, empty, vacancy, None),
        store_insert_history(prior, after, full.word, full.stamp, full.message),
        after.writer_view(full.stamp) == full.message,
        after.hist().is_max_timestamp(full.stamp),
        after.get_timestamp(full.message) matches Some(s) && full.stamp <= s,
    ensures front_history(after, empty, vacancy, Some(full)),
{
    assert(prior.hist().contains_timestamp(empty));
    assert(empty != full.stamp);
    assert(after.hist().contains_timestamp(empty));
    assert(empty < full.stamp);
    assert forall |stamp: nat| #[trigger] after.hist().contains_timestamp(stamp)
        && empty < stamp implies stamp == full.stamp by {
        if stamp != full.stamp {
            assert(prior.hist().contains_timestamp(stamp));
            assert(stamp <= empty);
        }
    };
}

/// The exact clear records the vacancy for the next generation of this slot.
pub(in crate::queues) proof fn record_retirement<V>(
    prior: AtomicPointsTo<V>, after: AtomicPointsTo<V>, full: nat, vacancy: V, clear: StoreData,
)
    requires
        prior.hist().is_max_timestamp(full),
        clear.order == Ordering::Relaxed,
        store_insert_history(prior, after, vacancy, clear.timestamp, clear.message_view),
        after.hist().is_max_timestamp(clear.timestamp),
    ensures
        full < clear.timestamp,
        front_history(after, clear.timestamp, vacancy, None),
{
    assert(after.hist().contains_timestamp(full));
    assert(full != clear.timestamp);
    assert(after.hist().get(clear.timestamp) == Some((vacancy, clear.message_view)));
}

} // verus!
