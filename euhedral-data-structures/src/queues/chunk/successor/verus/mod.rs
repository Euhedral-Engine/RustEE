// verus: proven
//! Seals successor custody and the receipts that transfer it.

use crate::queues::chunk::{Chunk, SlotStorage, raw_owner::ChunkLease};
use crate::queues::queue_utils::RingLayout;
use crate::queues::sp_access::verus::{EntryRight, ProducerTickets};
use crate::queues::verus::chunk_access::SuccessorWrite;
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

pub(in crate::queues) mod exchange;

verus! {

broadcast use group_view_history;

pub(in crate::queues) tracked struct StagedSuccessor<T, S: SlotStorage<T>> {
    lease: ViewAt<ChunkLease<T, S>>,
    write: Ghost<SuccessorWrite<Chunk<T, S>>>,
}

pub(in crate::queues) type StagedShareParts<T, S> = (
    ViewAt<Frac<ChunkLease<T, S>>>,
    Ghost<SuccessorWrite<Chunk<T, S>>>,
);

/// A staged fractional share of the successor chunk for single-role growth handoff.
pub(in crate::queues) tracked struct StagedShare<T, S: SlotStorage<T>> {
    share: ViewAt<Frac<ChunkLease<T, S>>>,
    write: Ghost<SuccessorWrite<Chunk<T, S>>>,
}

/// The old physical cursor, its tip, the pending ticket state, and the ring size.
pub(in crate::queues) type GrowthSource<C> = (AtomicPointsTo<*mut C>, nat, ProducerTickets, usize);

pub(in crate::queues) tracked struct StagedLink<T> {
    write: Ghost<SuccessorWrite<T>>,
    source: Option<Ghost<GrowthSource<T>>>,
}

impl<T> StagedLink<T> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<T> { self.write@ }

    pub(in crate::queues) closed spec fn source(&self) -> Option<GrowthSource<T>> {
        match self.source { None => None, Some(source) => Some(source@) }
    }
}

impl<T, S: SlotStorage<T>> StagedLink<Chunk<T, S>> {
    pub(in crate::queues) proof fn bind_cursor(
        tracked self,
        tracked cursor: &AtomicPointsTo<*mut Chunk<T, S>>,
        tracked prior: &ChunkLease<T, S>,
        tracked entry: &EntryRight,
        tracked tickets: &ProducerTickets,
        tracked view: &ViewSeen,
        ring: RingLayout, wire: i64, stamp: nat,
    ) -> (tracked staged: Self)
        requires
            self.source().is_none(),
            prior.binds(prior.pointer()), view@.contains(prior.initialized_at()),
            sees_latest(*cursor, view@, stamp), cursor.hist().get_value(stamp) == Some(prior.pointer()),
            entry.valid(), entry.activation() == tickets.active(),
            entry.owner() == Some(tickets.positions().head),
            prior.chunk_value().entry_location() == entry.activation().0,
            prior.chunk_value().slot_values().len() == ring.slots(),
            self.write().cell.loc() == prior.chunk_value().successor_location(),
            {
                let index = (wire as int / 2) % ring.slots() as int;
                &&& 0 <= index < ring.slots()
                &&& self.write().slot == S::physical_cell(prior.chunk_value().slot_values()[index])
            },
            tickets.valid(), tickets.visible(view@), !tickets.positions().bounded,
            tickets.positions().pending.is_some(),
            self.write().activation == tickets.positions().pending,
            tickets.tail_word().hist().get_value(tickets.positions().tail_stamp) == Some(wire),
        ensures
            staged.write() == self.write(),
            staged.source() == Some((*cursor, stamp, *tickets, ring.slots())),
    {
        StagedLink { write: Ghost(self.write()), source: Some(Ghost((*cursor, stamp, *tickets, ring.slots()))) }
    }
}

impl<T, S: SlotStorage<T>> StagedSuccessor<T, S> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<Chunk<T, S>> { self.write@ }

    pub(in crate::queues) closed spec fn custody(&self) -> ChunkLease<T, S> { self.lease.value() }

    pub(in crate::queues) closed spec fn matches(&self, point: AtomicPointsTo<*mut Chunk<T, S>>) -> bool {
        &&& self.write@.cell.matches(point)
        &&& self.custody().allocation_identity() == self.write@.cell.lease
        &&& self.custody().binds(self.write@.cell.lease.pointer())
        &&& self.write@.cell.stored_at().contains(self.lease.thread_view())
    }

    pub(super) proof fn match_write(&self, point: AtomicPointsTo<*mut Chunk<T, S>>)
        requires self.matches(point),
        ensures self.write().cell.matches(point),
    {}

    pub(super) proof fn seal(
        tracked lease: ViewAt<ChunkLease<T, S>>, write: SuccessorWrite<Chunk<T, S>>, point: AtomicPointsTo<*mut Chunk<T, S>>,
    ) -> (tracked staged: (Self, StagedLink<Chunk<T, S>>))
        requires
            write.cell.matches(point),
            lease.value().allocation_identity() == write.cell.lease,
            lease.value().binds(write.cell.lease.pointer()),
            write.cell.stored_at().contains(lease.thread_view()),
        ensures staged.0.write() == write, staged.0.matches(point), staged.0.custody() == lease.value(),
            staged.1.write() == write, staged.1.source().is_none(),
    {
        (Self { lease, write: Ghost(write) }, StagedLink { write: Ghost(write), source: None })
    }

    pub(super) proof fn into_owned(
        tracked self, point: AtomicPointsTo<*mut Chunk<T, S>>, tracked view: ViewSeen,
    ) -> (tracked lease: ChunkLease<T, S>)
        requires self.matches(point), view@.contains(self.write().cell.stored_at()),
        ensures
            lease == self.custody(),
            lease.binds(self.write().cell.lease.pointer()),
            lease.allocation_identity() == self.write().cell.lease,
            view@.contains(lease.initialized_at()),
    {
        let tracked lease = self.lease.into_inner(view);
        lease.expose_allocation_identity();
        ThreadView::contains_trans(view@, self.write().cell.stored_at(), lease.initialized_at());
        lease
    }

    /// Recovers the staged chunk lease before reopening a multi-producer resize so the new
    /// generation's `Life` can distribute fractional allocation shares across all slots and the consumer.
    pub(in crate::queues) proof fn into_mp_lease(
        tracked self, point: AtomicPointsTo<*mut Chunk<T, S>>, tracked view: ViewSeen,
    ) -> (tracked lease: ChunkLease<T, S>)
        requires self.matches(point), view@.contains(self.write().cell.stored_at()),
        ensures
            self.write().cell.matches(point),
            lease == self.custody(),
            lease.binds(self.write().cell.lease.pointer()),
            lease.allocation_identity() == self.write().cell.lease,
            view@.contains(lease.initialized_at()),
    {
        self.match_write(point);
        self.into_owned(point, view)
    }
}

impl<T, S: SlotStorage<T>> StagedShare<T, S> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<Chunk<T, S>> { self.write@ }

    pub(in crate::queues) closed spec fn custody(&self) -> Frac<ChunkLease<T, S>> { self.share.value() }

    pub(in crate::queues) closed spec fn matches(&self, point: AtomicPointsTo<*mut Chunk<T, S>>) -> bool {
        &&& self.write@.cell.matches(point)
        &&& self.custody().resource().allocation_identity() == self.write@.cell.lease
        &&& self.custody().resource().binds(self.write@.cell.lease.pointer())
        &&& self.write@.cell.stored_at().contains(self.share.thread_view())
    }

    pub(in crate::queues) closed spec fn from_parts(parts: StagedShareParts<T, S>) -> Self {
        Self { share: parts.0, write: parts.1 }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: StagedShareParts<T, S>)
        ensures Self::from_parts(parts) == self,
    {
        (self.share, self.write)
    }

    pub(in crate::queues) proof fn unpack(tracked parts: StagedShareParts<T, S>) -> (tracked staged: Self)
        ensures staged == Self::from_parts(parts),
    {
        Self { share: parts.0, write: parts.1 }
    }

    pub(super) proof fn seal(
        tracked share: ViewAt<Frac<ChunkLease<T, S>>>, write: SuccessorWrite<Chunk<T, S>>,
        point: AtomicPointsTo<*mut Chunk<T, S>>,
    ) -> (tracked staged: (Self, StagedLink<Chunk<T, S>>))
        requires
            write.cell.matches(point),
            share.value().resource().allocation_identity() == write.cell.lease,
            share.value().resource().binds(write.cell.lease.pointer()),
            write.cell.stored_at().contains(share.thread_view()),
        ensures
            staged.0.write() == write, staged.0.matches(point), staged.0.custody() == share.value(),
            staged.1.write() == write, staged.1.source().is_none(),
    {
        (Self { share, write: Ghost(write) }, StagedLink { write: Ghost(write), source: None })
    }

    pub(super) proof fn match_write(&self, point: AtomicPointsTo<*mut Chunk<T, S>>)
        requires self.matches(point),
        ensures self.write().cell.matches(point),
    {}

    pub(in crate::queues) proof fn into_share(
        tracked self, point: AtomicPointsTo<*mut Chunk<T, S>>, tracked view: ViewSeen,
    ) -> (tracked share: Frac<ChunkLease<T, S>>)
        requires self.matches(point), view@.contains(self.write().cell.stored_at()),
        ensures
            share == self.custody(),
            share.resource().binds(self.write().cell.lease.pointer()),
            share.resource().allocation_identity() == self.write().cell.lease,
            view@.contains(share.resource().initialized_at()),
    {
        let tracked share = self.share.into_inner(view);
        share.resource().expose_allocation_identity();
        ThreadView::contains_trans(view@, self.write().cell.stored_at(), share.resource().initialized_at());
        share
    }
}

pub(in crate::queues) tracked struct SuccessorRead<T> {
    write: Ghost<SuccessorWrite<T>>,
    read: Ghost<LoadData>,
    link_read: Ghost<LoadData>,
    before: Ghost<ThreadView>,
    after: Ghost<ThreadView>,
}

impl<T> SuccessorRead<T> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<T> { self.write@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> LoadData { self.read@ }

    pub(in crate::queues) closed spec fn link_receipt(&self) -> LoadData { self.link_read@ }

    pub(in crate::queues) closed spec fn before(&self) -> ThreadView { self.before@ }

    pub(in crate::queues) open spec fn followed_link<A>(&self, publication: &LinkPublication<T, A>) -> bool {
        &&& self.write() == publication.successor()
        &&& self.link_receipt().order == Ordering::Acquire
        &&& self.link_receipt().timestamp == publication.receipt().timestamp
        &&& self.link_receipt().message_view == publication.receipt().message_view
        &&& self.after().contains(publication.receipt().message_view)
    }

    pub(in crate::queues) closed spec fn after(&self) -> ThreadView { self.after@ }

    pub(in crate::queues) closed spec fn matches(&self, point: AtomicPointsTo<*mut T>) -> bool {
        &&& self.write@.cell.matches(point)
        &&& self.read@.order == Ordering::Acquire
        &&& self.read@.timestamp == self.write@.cell.stamp()
        &&& load_acquire(point, self.before@, self.after@, self.write@.cell.lease.pointer(),
            self.read@.timestamp, self.read@.message_view)
    }
    pub(super) proof fn confirm(
        write: SuccessorWrite<T>, point: AtomicPointsTo<*mut T>, read: LoadData,
        tracked link: LinkHandoff<T>, before: ThreadView, after: ThreadView,
    ) -> (tracked followed: Self)
        requires
            write.cell.matches(point), read.order == Ordering::Acquire, read.timestamp == write.cell.stamp(),
            link.covers(write, before),
            load_acquire(point, before, after, write.cell.lease.pointer(), read.timestamp, read.message_view),
        ensures
            followed.write() == write, followed.receipt() == read, followed.matches(point),
            followed.before() == before, followed.after() == after,
            followed.link_receipt() == link.receipt(),
            followed.link_receipt().order == Ordering::Acquire,
            after.contains(followed.link_receipt().message_view),
    {
        link.visible(write, before);
        ThreadView::contains_trans(after, before, link.receipt().message_view);
        Self { write: Ghost(write), read: Ghost(read), link_read: Ghost(link.receipt()), before: Ghost(before), after: Ghost(after) }
    }

    pub(super) proof fn visible(&self, point: AtomicPointsTo<*mut T>, view: ThreadView)
        requires self.matches(point), view.contains(self.after()),
        ensures
            point.hist().is_max_timestamp(self.receipt().timestamp),
            point.get_timestamp(view) matches Some(seen) && self.receipt().timestamp <= seen,
    {
        point.get_timestamp_monotonic(view, self.after());
    }

}

pub(in crate::queues) type LinkPublicationParts<T, A> = Ghost<(SuccessorWrite<T>, A, StoreData)>;

pub(in crate::queues) tracked struct LinkPublication<T, A> {
    successor: Ghost<SuccessorWrite<T>>,
    marker: Ghost<A>,
    release: Ghost<StoreData>,
}

impl<T, A> LinkPublication<T, A> {
    pub(in crate::queues) closed spec fn from_parts(parts: LinkPublicationParts<T, A>) -> Self {
        Self { successor: Ghost(parts@.0), marker: Ghost(parts@.1), release: Ghost(parts@.2) }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: LinkPublicationParts<T, A>)
        ensures Self::from_parts(parts) == self,
    {
        Ghost((self.successor@, self.marker@, self.release@))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: LinkPublicationParts<T, A>) -> (tracked pub_rec: Self)
        ensures pub_rec == Self::from_parts(parts),
    {
        Self { successor: Ghost(parts@.0), marker: Ghost(parts@.1), release: Ghost(parts@.2) }
    }
}

/// Evidence for cursor advancement. The consumer's successor lease stays separate.
pub(in crate::queues) tracked struct ReleasedSuccessor<T> {
    successor: Ghost<SuccessorWrite<T>>,
    release: Ghost<StoreData>,
    source: Ghost<GrowthSource<T>>,
}

impl<T> ReleasedSuccessor<T> {
    pub(in crate::queues) closed spec fn source(&self) -> GrowthSource<T> { self.source@ }

    pub(in crate::queues) closed spec fn successor(&self) -> SuccessorWrite<T> { self.successor@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> StoreData { self.release@ }

    pub(in crate::queues) open spec fn valid(&self) -> bool {
        &&& self.receipt().order == Ordering::Release
        &&& self.receipt().message_view.contains(self.successor().cell.stored_at())
        &&& self.successor().activation == self.source().2.positions().pending
    }

    pub(in crate::queues) open spec fn issued(
        staged: StagedLink<T>, receipt: StoreData, result: Option<Self>,
    ) -> bool {
        match staged.source() {
            None => result.is_none(),
            Some(source) => result matches Some(released)
                && released.valid() && released.source() == source
                && released.successor() == staged.write() && released.receipt() == receipt,
        }
    }
}

impl<T, A> LinkPublication<T, A> {
    pub(in crate::queues) closed spec fn successor(&self) -> SuccessorWrite<T> { self.successor@ }

    pub(in crate::queues) closed spec fn marker(&self) -> A { self.marker@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> StoreData { self.release@ }

    pub(in crate::queues) closed spec fn recorded_by(&self, point: AtomicPointsTo<A>) -> bool {
        &&& point.loc() == self.successor@.slot
        &&& point.hist().get(self.release@.timestamp) == Some((self.marker@, self.release@.message_view))
        &&& self.release@.order == Ordering::Release
        &&& self.release@.message_view.contains(self.successor@.cell.stored_at())
    }

    pub(in crate::queues) proof fn expose_record(&self, point: AtomicPointsTo<A>)
        requires self.recorded_by(point),
        ensures
            point.loc() == self.successor().slot,
            point.hist().get(self.receipt().timestamp) == Some((self.marker(), self.receipt().message_view)),
            self.receipt().order == Ordering::Release,
            self.receipt().message_view.contains(self.successor().cell.stored_at()),
    {}

    pub(in crate::queues) proof fn prove_recorded_by(&self, point: AtomicPointsTo<A>)
        requires
            point.loc() == self.successor().slot,
            point.hist().get(self.receipt().timestamp) == Some((self.marker(), self.receipt().message_view)),
            self.receipt().order == Ordering::Release,
            self.receipt().message_view.contains(self.successor().cell.stored_at()),
        ensures self.recorded_by(point),
    {}

}

pub(in crate::queues) tracked struct LinkHandoff<T> {
    successor: Ghost<SuccessorWrite<T>>,
    acquire: Ghost<LoadData>,
    seen: Ghost<ThreadView>,
}

impl<T> LinkHandoff<T> {
    pub(in crate::queues) closed spec fn receipt(&self) -> LoadData { self.acquire@ }

    pub(in crate::queues) closed spec fn covers(&self, successor: SuccessorWrite<T>, view: ThreadView) -> bool {
        &&& self.successor@ == successor
        &&& self.acquire@.order == Ordering::Acquire
        &&& self.seen@.contains(successor.cell.stored_at())
        &&& self.seen@.contains(self.acquire@.message_view)
        &&& view.contains(self.seen@)
    }

    pub(in crate::queues) open spec fn acquired_from<A>(
        &self, publication: &LinkPublication<T, A>, view: ThreadView,
    ) -> bool {
        &&& self.covers(publication.successor(), view)
        &&& self.receipt().timestamp == publication.receipt().timestamp
        &&& self.receipt().message_view == publication.receipt().message_view
        &&& view.contains(publication.receipt().message_view)
    }

    pub(super) proof fn visible(&self, successor: SuccessorWrite<T>, view: ThreadView)
        requires self.covers(successor, view),
        ensures
            view.contains(successor.cell.stored_at()),
            self.receipt().order == Ordering::Acquire,
            view.contains(self.receipt().message_view),
    {}

}

pub(in crate::queues::chunk) proof fn published_link<T, A>(
    tracked staged: StagedLink<T>, old_point: AtomicPointsTo<A>, point: AtomicPointsTo<A>, marker: A,
    before: ThreadView, after: ThreadView, release: StoreData,
) -> (tracked result: (LinkPublication<T, A>, Option<ReleasedSuccessor<T>>))
    requires
        old_point.loc() == staged.write().slot,
        before.contains(staged.write().cell.stored_at()),
        release.order == Ordering::Release,
        staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending,
        store_release(old_point, point, before, after, marker, release.timestamp, release.message_view),
    ensures
        result.0.successor() == staged.write(),
        result.0.marker() == marker,
        result.0.receipt() == release,
        result.0.recorded_by(point),
        ReleasedSuccessor::issued(staged, release, result.1),
{
    ThreadView::contains_strict_contains(after, before);
    ThreadView::contains_trans(after, before, staged.write().cell.stored_at());
    let tracked publication = LinkPublication {
        successor: Ghost(staged.write()), marker: Ghost(marker), release: Ghost(release),
    };
    let ghost write = staged.write();
    let tracked cursor = match staged.source {
        None => None,
        Some(source) => Some(ReleasedSuccessor {
            successor: Ghost(write), release: Ghost(release), source: Ghost(source@),
        }),
    };
    (publication, cursor)
}

pub(in crate::queues) proof fn acquired_link<T, A>(
    publication: &LinkPublication<T, A>, point: AtomicPointsTo<A>,
    value: A, before: ThreadView, after: ThreadView, read: LoadData,
) -> (tracked handoff: Option<LinkHandoff<T>>)
    requires
        publication.recorded_by(point),
        read.order == Ordering::Acquire,
        load_acquire(point, before, after, value, read.timestamp, read.message_view),
    ensures
        handoff.is_some() == (read.timestamp == publication.receipt().timestamp),
        handoff matches Some(found) ==> {
            &&& value == publication.marker()
            &&& found.receipt() == read
            &&& found.acquired_from(publication, after)
        },
{
    if read.timestamp == publication.receipt().timestamp {
        assert(read.message_view == publication.receipt().message_view);
        Some(LinkHandoff { successor: Ghost(publication.successor()), acquire: Ghost(read), seen: Ghost(after) })
    } else {
        None
    }
}

} // verus!
