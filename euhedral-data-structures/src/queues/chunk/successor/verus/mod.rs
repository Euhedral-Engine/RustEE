// verus: proven
//! Seals successor custody and the receipts that transfer it.

use crate::queues::chunk::{Chunk, SlotStorage, raw_owner::ChunkLease};
use crate::queues::verus::chunk_access::SuccessorWrite;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) tracked struct StagedSuccessor<T, S: SlotStorage<T>> {
    lease: ViewAt<ChunkLease<T, S>>,
    write: Ghost<SuccessorWrite<Chunk<T, S>>>,
}

pub(in crate::queues) tracked struct StagedLink<T> {
    write: Ghost<SuccessorWrite<T>>,
}

impl<T> StagedLink<T> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<T> { self.write@ }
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
            staged.1.write() == write,
    {
        (Self { lease, write: Ghost(write) }, StagedLink { write: Ghost(write) })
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
}

pub(in crate::queues) tracked struct SuccessorRead<T> {
    write: Ghost<SuccessorWrite<T>>,
    read: Ghost<LoadData>,
    before: Ghost<ThreadView>,
    after: Ghost<ThreadView>,
}

impl<T> SuccessorRead<T> {
    pub(in crate::queues) closed spec fn write(&self) -> SuccessorWrite<T> { self.write@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> LoadData { self.read@ }

    pub(in crate::queues) closed spec fn before(&self) -> ThreadView { self.before@ }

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
        before: ThreadView, after: ThreadView,
    ) -> (tracked followed: Self)
        requires
            write.cell.matches(point), read.order == Ordering::Acquire, read.timestamp == write.cell.stamp(),
            load_acquire(point, before, after, write.cell.lease.pointer(), read.timestamp, read.message_view),
        ensures
            followed.write() == write, followed.receipt() == read, followed.matches(point),
            followed.before() == before, followed.after() == after,
    {
        Self { write: Ghost(write), read: Ghost(read), before: Ghost(before), after: Ghost(after) }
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

pub(in crate::queues) tracked struct LinkPublication<T, A> {
    successor: Ghost<SuccessorWrite<T>>,
    marker: Ghost<A>,
    release: Ghost<StoreData>,
}

/// Evidence for cursor advancement. The consumer's successor lease stays separate.
pub(in crate::queues) tracked struct ReleasedSuccessor<T> {
    successor: Ghost<SuccessorWrite<T>>,
    release: Ghost<StoreData>,
}

impl<T> ReleasedSuccessor<T> {
    pub(in crate::queues) closed spec fn successor(&self) -> SuccessorWrite<T> { self.successor@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> StoreData { self.release@ }

    pub(in crate::queues) open spec fn valid(&self) -> bool {
        &&& self.receipt().order == Ordering::Release
        &&& self.receipt().message_view.contains(self.successor().cell.stored_at())
    }
}

impl<T, A> LinkPublication<T, A> {
    pub(in crate::queues) closed spec fn successor(&self) -> SuccessorWrite<T> { self.successor@ }

    pub(in crate::queues) closed spec fn marker(&self) -> A { self.marker@ }

    pub(in crate::queues) closed spec fn receipt(&self) -> StoreData { self.release@ }

    pub(in crate::queues) proof fn released_successor(&self, point: AtomicPointsTo<A>)
        -> (tracked released: ReleasedSuccessor<T>)
        requires self.recorded_by(point),
        ensures
            released.valid(),
            released.successor() == self.successor(), released.receipt() == self.receipt(),
    {
        ReleasedSuccessor { successor: Ghost(self.successor()), release: Ghost(self.receipt()) }
    }

    pub(in crate::queues) closed spec fn recorded_by(&self, point: AtomicPointsTo<A>) -> bool {
        &&& point.loc() == self.successor@.slot
        &&& point.hist().get(self.release@.timestamp) == Some((self.marker@, self.release@.message_view))
        &&& self.release@.order == Ordering::Release
        &&& self.release@.message_view.contains(self.successor@.cell.stored_at())
    }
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
        &&& view.contains(self.seen@)
    }
    pub(super) proof fn visible(&self, successor: SuccessorWrite<T>, view: ThreadView)
        requires self.covers(successor, view),
        ensures view.contains(successor.cell.stored_at()),
    {}

}

pub(super) proof fn published_link<T, A>(
    successor: SuccessorWrite<T>, old_point: AtomicPointsTo<A>, point: AtomicPointsTo<A>, marker: A,
    before: ThreadView, after: ThreadView, release: StoreData,
) -> (tracked publication: LinkPublication<T, A>)
    requires
        old_point.loc() == successor.slot,
        before.contains(successor.cell.stored_at()),
        release.order == Ordering::Release,
        store_release(old_point, point, before, after, marker, release.timestamp, release.message_view),
    ensures
        publication.successor() == successor,
        publication.marker() == marker,
        publication.receipt() == release,
        publication.recorded_by(point),
{
    LinkPublication { successor: Ghost(successor), marker: Ghost(marker), release: Ghost(release) }
}

pub(super) proof fn acquired_link<T, A>(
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
            &&& found.covers(publication.successor(), after)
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
