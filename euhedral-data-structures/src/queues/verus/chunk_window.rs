// verus: proven
//! The shared interval and custody of physical reuse cells.

use super::bounded_fifo;
use super::chunk_access::CellLease;
use super::chunk_history::CursorHistory;
use super::chunk_reuse::{cell_identity, counter, stage_cell};
use crate::box_lease::BoxLease;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
use vstd::arithmetic::power2::pow2;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_thread_view_axioms;

/// The most recent observation of the other cursor and a view that covers it.
pub(in crate::queues) ghost struct Side {
    pub(in crate::queues) allocating: bool,
    pub(in crate::queues) position: int,
    pub(in crate::queues) peer_sample: nat,
    pub(in crate::queues) peer_position: int,
    pub(in crate::queues) view: ThreadView,
    pub(in crate::queues) pending: bool,
}

pub(in crate::queues) ghost enum SampleFrom {
    OwnHead,
    OwnTail,
    PeerHead,
    PeerTail,
}

impl SampleFrom {
    pub(in crate::queues) open spec fn head(self) -> bool {
        self is OwnHead || self is PeerHead
    }

    pub(in crate::queues) open spec fn peer(self) -> bool {
        self is PeerHead || self is PeerTail
    }
}

pub(in crate::queues) type SideRight = GhostVar<Side>;

pub(in crate::queues) type IdleRights<'a> = Option<(&'a SideRight, &'a SideRight)>;

pub(in crate::queues) type PayloadPredicate<T> = spec_fn(T) -> bool;
pub(in crate::queues) type PayloadView<T> = spec_fn(T) -> Option<ThreadView>;

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) ghost struct RingKey<T> {
    pub(in crate::queues) head: CellId,
    pub(in crate::queues) tail: CellId,
    pub(in crate::queues) head_owner: Loc,
    pub(in crate::queues) tail_owner: Loc,
    pub(in crate::queues) cells: Seq<CellId>,
    pub(in crate::queues) max: usize,
    pub(in crate::queues) shift: nat,
    pub(in crate::queues) mask: usize,
    pub(in crate::queues) accepts: PayloadPredicate<T>,
    pub(in crate::queues) required_view: PayloadView<T>,
}

impl<T> RingKey<T> {
    pub(in crate::queues) open spec fn covers_payload(&self, value: T, view: ThreadView) -> bool {
        (self.required_view)(value) matches Some(required) ==> view.contains(required)
    }

    pub(in crate::queues) proof fn keep_payload_view(&self, value: T, before: ThreadView, after: ThreadView)
        requires self.covers_payload(value, before), after.contains(before),
        ensures self.covers_payload(value, after),
    {}

    pub(in crate::queues) open spec fn observes_idle(&self, rights: IdleRights, view: ThreadView) -> bool {
        rights matches Some((head, tail)) ==> {
            &&& head.id() == self.head_owner
            &&& tail.id() == self.tail_owner
            &&& !head@.pending && !tail@.pending
            &&& view.contains(head@.view) && view.contains(tail@.view)
        }
    }

    pub(in crate::queues) open spec fn layout(&self) -> bool {
        &&& self.shift < usize::BITS
        &&& self.mask == pow2(self.shift) - 1
        &&& self.max <= self.cells.len()
        &&& self.cells.len() == if self.max == 0 { 0 } else { pow2(self.shift) }
    }

    pub(in crate::queues) open spec fn index(&self, ticket: int) -> usize {
        counter(ticket) & self.mask
    }

    pub(in crate::queues) proof fn index_in_range(&self, ticket: int)
        requires self.layout(), self.max > 0,
        ensures self.index(ticket) < self.cells.len(),
    {
        cell_identity(ticket, self.shift, self.mask);
    }
}

pub(in crate::queues) tracked struct PhysicalCell<T> {
    pub(in crate::queues) point: AtomicPointsTo<*mut T>,
    pub(in crate::queues) last: Ghost<(nat, ThreadView)>,
}

impl<T> PhysicalCell<T> {
    pub(in crate::queues) open spec fn valid(&self, loc: CellId) -> bool {
        &&& self.point.loc() == loc
        &&& self.point.hist().is_max_timestamp(self.last@.0)
        &&& self.point.get_timestamp(self.last@.1) matches Some(seen) && self.last@.0 <= seen
    }

    pub(in crate::queues) open spec fn owns(&self, lease: CellLease<T>) -> bool {
        &&& lease.matches(self.point)
        &&& self.last@ == (lease.stamp(), lease.stored_at())
    }
}

pub(in crate::queues) type CellParts<T> = (AtomicPointsTo<*mut T>, Ghost<(nat, ThreadView)>);
pub(in crate::queues) type LeaseParts<T> = (ViewAt<BoxLease<T>>, Ghost<(CellId, nat, ThreadView)>);
type CursorParts = (AtomicPointsTo<usize>, (Ghost<Map<nat, int>>, Ghost<nat>));
type WindowParts<T> = (
    (CursorParts, CursorParts),
    ((GhostVarAuth<Side>, GhostVarAuth<Side>), (Map<usize, CellParts<T>>, Map<int, LeaseParts<T>>)),
);

pub(in crate::queues) open spec fn physical_cells<T>(key: RingKey<T>, cells: Map<usize, CellParts<T>>, view: ThreadView) -> bool {
    &&& forall|index: usize| #[trigger] cells.contains_key(index) <==> index < key.cells.len()
    &&& forall|index: usize| index < key.cells.len() ==> {
        let (point, last) = #[trigger] cells[index];
        &&& PhysicalCell { point, last }.valid(key.cells[index as int])
        &&& view.contains(last@.1)
    }
}

pub(in crate::queues) open spec fn live_entry<T>(
    key: RingKey<T>, cells: Map<usize, CellParts<T>>, leased: Map<int, LeaseParts<T>>, ticket: int,
) -> bool {
    let (sealed, write) = leased[ticket];
    let index = key.index(ticket);
    let (point, last) = cells[index];
    let lease = CellLease { lease: sealed.value(), write };
    &&& index < key.cells.len()
    &&& PhysicalCell { point, last }.owns(lease)
    &&& lease.stored_at().contains(sealed.thread_view())
    &&& (key.accepts)(lease.lease.value())
    &&& key.covers_payload(lease.lease.value(), lease.stored_at())
}

pub(in crate::queues) open spec fn live_leases<T>(
    key: RingKey<T>, cells: Map<usize, CellParts<T>>, leased: Map<int, LeaseParts<T>>, first: int, end: int,
) -> bool {
    &&& bounded_fifo::occupies(leased, first, end)
    &&& forall|ticket: int| first <= ticket < end ==> #[trigger] live_entry(key, cells, leased, ticket)
}

pub(in crate::queues) open spec fn publications<T>(
    tail: CursorHistory, leased: Map<int, LeaseParts<T>>, first: int, end: int,
) -> bool {
    forall|ticket: int, stamp: nat| #![trigger leased[ticket], tail.has(stamp)]
        first <= ticket < end && tail.has(stamp) && ticket < tail.position(stamp)
            ==> tail.message(stamp).contains(leased[ticket].1@.2)
}

proof fn preserve_physical<T>(
    key: RingKey<T>, cells: Map<usize, CellParts<T>>, prior: ThreadView, next: ThreadView,
)
    requires physical_cells(key, cells, prior), next.contains(prior),
    ensures physical_cells(key, cells, next),
{
    assert forall |i: usize| i < key.cells.len() implies next.contains(#[trigger] cells[i].1@.1) by {
        let cell = cells[i];
        assert(prior.contains(cell.1@.1));
    };
}

pub(in crate::queues) tracked struct Window<T> {
    pub(in crate::queues) head: CursorHistory,
    pub(in crate::queues) tail: CursorHistory,
    pub(in crate::queues) taker: GhostVarAuth<Side>,
    pub(in crate::queues) returner: GhostVarAuth<Side>,
    pub(in crate::queues) cells: Map<usize, CellParts<T>>,
    pub(in crate::queues) leased: Map<int, LeaseParts<T>>,
}

impl<T> Window<T> {
    pub(in crate::queues) open spec fn cell(&self, index: usize) -> PhysicalCell<T> {
        let (point, last) = self.cells[index];
        PhysicalCell { point, last }
    }

    pub(in crate::queues) open spec fn lease(&self, ticket: int) -> CellLease<T> {
        let (lease, write) = self.leased[ticket];
        CellLease { lease: lease.value(), write }
    }

    pub(in crate::queues) open spec fn from_parts(parts: WindowParts<T>) -> Self {
        let (((head_point, (head_positions, head_latest)), (tail_point, (tail_positions, tail_latest))),
            ((taker, returner), (cells, leased))) = parts;
        Self {
            head: CursorHistory { point: head_point, positions: head_positions, latest: head_latest },
            tail: CursorHistory { point: tail_point, positions: tail_positions, latest: tail_latest },
            taker,
            returner,
            cells,
            leased,
        }
    }

    pub(in crate::queues) proof fn unpack(tracked parts: WindowParts<T>, key: RingKey<T>) -> (tracked window: Self)
        requires ReuseInterval::inv(key, parts),
        ensures window == Self::from_parts(parts), window.valid(key),
    {
        let tracked (((head_point, (head_positions, head_latest)), (tail_point, (tail_positions, tail_latest))),
            ((taker, returner), (cells, leased))) = parts;
        Window {
            head: CursorHistory { point: head_point, positions: head_positions, latest: head_latest },
            tail: CursorHistory { point: tail_point, positions: tail_positions, latest: tail_latest },
            taker, returner, cells, leased,
        }
    }

    pub(in crate::queues) proof fn pack(tracked self, key: RingKey<T>) -> (tracked parts: WindowParts<T>)
        requires self.valid(key),
        ensures Self::from_parts(parts) == self, ReuseInterval::inv(key, parts),
    {
        (( (self.head.point, (self.head.positions, self.head.latest)),
            (self.tail.point, (self.tail.positions, self.tail.latest)) ),
            ((self.taker, self.returner), (self.cells, self.leased)))
    }

    pub(in crate::queues) open spec fn first(&self) -> int {
        self.head.tip() + if self.taker@.pending { 1int } else { 0int }
    }

    pub(in crate::queues) open spec fn end(&self) -> int {
        self.tail.tip() + if self.returner@.pending { 1int } else { 0int }
    }

    pub(in crate::queues) open spec fn valid(&self, key: RingKey<T>) -> bool {
        let returning = self.returner@;
        let taking = self.taker@;
        let head = self.head.tip();
        let tail = self.tail.tip();
        &&& key.layout()
        &&& self.head.valid()
        &&& self.tail.valid()
        &&& self.head.loc() == key.head
        &&& self.tail.loc() == key.tail
        &&& self.taker.id() == key.head_owner
        &&& self.returner.id() == key.tail_owner
        &&& key.head_owner != key.tail_owner
        &&& taking.allocating && !returning.allocating
        &&& head <= tail
        &&& taking.position == head
        &&& returning.position == tail
        &&& returning.peer_position == self.head.position(returning.peer_sample)
        &&& taking.peer_position == self.tail.position(taking.peer_sample)
        &&& taking.pending ==> head < tail
        &&& self.end() - head <= key.max
        &&& self.head.has(returning.peer_sample)
        &&& self.tail.has(taking.peer_sample)
        &&& self.end() - self.head.position(returning.peer_sample) <= key.max
        &&& self.first() <= self.tail.position(taking.peer_sample)
        &&& self.head.seen(returning.view, returning.peer_sample)
        &&& self.tail.seen(returning.view, self.tail.stamp())
        &&& self.tail.seen(taking.view, taking.peer_sample)
        &&& self.head.seen(taking.view, self.head.stamp())
        &&& taking.view.contains(self.tail.message(taking.peer_sample))
        &&& physical_cells(key, self.cells, returning.view)
        &&& live_leases(key, self.cells, self.leased, self.first(), self.end())
        &&& publications(self.tail, self.leased, self.first(), self.end())
    }

    pub(in crate::queues) proof fn allocated_cell(&self, key: RingKey<T>, idx: usize)
        requires self.valid(key), idx < key.cells.len(),
        ensures
            self.cells.contains_key(idx), self.cell(idx).valid(key.cells[idx as int]),
            self.returner@.view.contains(self.cell(idx).last@.1),
    {
        assert(self.cells.contains_key(idx));
        let raw = self.cells[idx];
        assert(self.cell(idx).valid(key.cells[idx as int]));
    }

    pub(in crate::queues) proof fn live_cell(&self, key: RingKey<T>, ticket: int)
        requires self.valid(key), self.first() <= ticket < self.end(),
        ensures
            self.leased.contains_key(ticket), key.index(ticket) < key.cells.len(),
            self.cell(key.index(ticket)).owns(self.lease(ticket)),
            self.lease(ticket).stored_at().contains(self.leased[ticket].0.thread_view()),
            (key.accepts)(self.lease(ticket).lease.value()),
            key.covers_payload(self.lease(ticket).lease.value(), self.lease(ticket).stored_at()),
    {
        assert(self.leased.contains_key(ticket));
        assert(live_entry(key, self.cells, self.leased, ticket));
    }

    pub(in crate::queues) proof fn published_cell(&self, key: RingKey<T>, ticket: int, stamp: nat)
        requires self.valid(key), self.first() <= ticket < self.end(),
            self.tail.has(stamp), ticket < self.tail.position(stamp),
        ensures self.tail.message(stamp).contains(self.lease(ticket).stored_at()),
    {
        self.live_cell(key, ticket);
    }

    pub(in crate::queues) proof fn sample_head(
        tracked &mut self, key: RingKey<T>, tracked owner: &mut SideRight,
        sample: nat, view: ThreadView,
    )
        requires
            old(self).valid(key), old(owner).id() == key.tail_owner,
            old(owner)@.peer_sample <= sample <= old(self).head.stamp(),
            old(self).head.has(sample),
            old(self).head.position(old(owner)@.peer_sample) <= old(self).head.position(sample),
            old(self).head.seen(view, sample), view.contains(old(owner)@.view),
        ensures
            final(self).valid(key), final(owner).id() == key.tail_owner,
            final(owner)@ == (Side { position: old(owner)@.position, peer_sample: sample,
                peer_position: old(self).head.position(sample), view, ..old(owner)@ }),
            final(self).head == old(self).head, final(self).tail == old(self).tail,
            final(self).cells == old(self).cells, final(self).leased == old(self).leased,
    {
        self.returner.agree(owner);
        let ghost prior = *self;
        let ghost next = Side { peer_sample: sample, peer_position: self.head.position(sample), view, ..owner@ };
        self.returner.update(owner, next);
        prior.tail.point.get_timestamp_monotonic(view, prior.returner@.view);
        assert(self.tail.seen(view, self.tail.stamp()));
        assert(self.first() == prior.first() && self.end() == prior.end());
        assert(live_leases(key, self.cells, self.leased, self.first(), self.end()));
        assert(publications(self.tail, self.leased, self.first(), self.end()));
        preserve_physical(key, self.cells, prior.returner@.view, view);
    }

    pub(in crate::queues) proof fn sample_tail(
        tracked &mut self, key: RingKey<T>, tracked owner: &mut SideRight,
        sample: nat, view: ThreadView,
    )
        requires
            old(self).valid(key), old(owner).id() == key.head_owner,
            old(owner)@.peer_sample <= sample <= old(self).tail.stamp(),
            old(self).tail.has(sample),
            old(self).tail.position(old(owner)@.peer_sample) <= old(self).tail.position(sample),
            old(self).tail.seen(view, sample),
            view.contains(old(owner)@.view), view.contains(old(self).tail.message(sample)),
        ensures
            final(self).valid(key), final(owner).id() == key.head_owner,
            final(owner)@ == (Side { position: old(owner)@.position, peer_sample: sample,
                peer_position: old(self).tail.position(sample), view, ..old(owner)@ }),
            final(self).head == old(self).head, final(self).tail == old(self).tail,
            final(self).cells == old(self).cells, final(self).leased == old(self).leased,
    {
        self.taker.agree(owner);
        let ghost prior = *self;
        let ghost next = Side { peer_sample: sample, peer_position: self.tail.position(sample), view, ..owner@ };
        self.taker.update(owner, next);
        prior.head.point.get_timestamp_monotonic(view, prior.taker@.view);
    }
    /// Attaches the staged lease to the new physical write before publishing the tail.
    pub(in crate::queues) proof fn stage(
        tracked &mut self, prior: Self, key: RingKey<T>, tracked right: &mut SideRight,
        index: usize, view: ThreadView, tracked lease: LeaseParts<T>,
    )
        requires
            prior.valid(key),
            *old(self) == (Self { cells: old(self).cells, ..prior }),
            old(right).id() == key.tail_owner,
            !prior.returner@.pending,
            prior.tail.tip() - prior.returner@.peer_position < key.max,
            index < key.cells.len(),
            index == key.index(prior.tail.tip()),
            old(self).cells.contains_key(index),
            old(self).cells == prior.cells.insert(index, old(self).cells[index]),
            old(self).cell(index).valid(key.cells[index as int]),
            old(self).cell(index).owns(CellLease { lease: lease.0.value(), write: lease.1 }),
            lease.1@.2 == view,
            view.contains(lease.0.thread_view()),
            (key.accepts)(lease.0.value().value()),
            key.covers_payload(lease.0.value().value(), view),
            view.contains(prior.returner@.view),
        ensures
            final(self).valid(key),
            final(right).id() == key.tail_owner,
            final(right)@ == (Side { pending: true, view, ..old(right)@ }),
            final(self).leased == prior.leased.insert(prior.tail.tip(), lease),
    {
        self.returner.agree(right);
        let ghost at = prior.tail.tip();
        prior.head.position_at_most_tip(prior.returner@.peer_sample);
        assert(0 <= at - prior.head.tip() < key.max <= pow2(key.shift));
        bounded_fifo::append(&mut self.leased, prior.first(), at, key.max, lease);
        self.returner.update(right, Side { pending: true, view, ..right@ });
        prior.head.point.get_timestamp_monotonic(view, prior.returner@.view);
        prior.tail.point.get_timestamp_monotonic(view, prior.returner@.view);
        assert(self.end() == at + 1);
        assert(self.first() == prior.first());
        assert(self.end() - self.returner@.peer_position <= key.max);
        assert(self.end() - self.head.tip() <= key.max);
        assert(self.cells.dom() == prior.cells.dom()) by {
            assert(self.cells.dom() =~= prior.cells.dom());
        };
        assert forall |i: usize| i < key.cells.len() implies {
            let (point, last) = #[trigger] self.cells[i];
            &&& PhysicalCell { point, last }.valid(key.cells[i as int])
            &&& view.contains(last@.1)
        } by {
            if i != index {
                prior.allocated_cell(key, i);
                assert(self.cells[i] == prior.cells[i]);
                assert(prior.returner@.view.contains(prior.cell(i).last@.1));
            }
        };
        assert(physical_cells(key, self.cells, view));
        assert forall |ticket: int| self.first() <= ticket < self.end()
            implies #[trigger] live_entry(key, self.cells, self.leased, ticket) by {
            if ticket != at {
                assert(prior.first() <= ticket < prior.end());
                prior.live_cell(key, ticket);
                stage_cell(ticket, prior.head.tip(), at, key.max, key.shift, key.mask);
                assert(self.lease(ticket) == prior.lease(ticket));
                assert(key.index(ticket) < key.cells.len());
                assert(self.leased[ticket] == prior.leased[ticket]);
                assert(self.cells[key.index(ticket)] == prior.cells[key.index(ticket)]);
            }
        };
        assert(live_leases(key, self.cells, self.leased, self.first(), self.end()));
        assert forall |ticket: int, stamp: nat|
            #![trigger self.leased[ticket], self.tail.has(stamp)]
            self.first() <= ticket < self.end() && self.tail.has(stamp)
                && ticket < self.tail.position(stamp)
            implies self.tail.message(stamp).contains(self.leased[ticket].1@.2) by {
            self.tail.position_at_most_tip(stamp);
            assert(self.tail.position(stamp) <= at);
            assert(ticket != at);
            prior.published_cell(key, ticket, stamp);
            assert(self.leased[ticket] == prior.leased[ticket]);
        };
        assert(publications(self.tail, self.leased, self.first(), self.end()));
    }

    /// Removes the exact lease after loading its pointer and before advancing the head.
    pub(in crate::queues) proof fn take(
        tracked &mut self, key: RingKey<T>, tracked right: &mut SideRight, view: ThreadView,
    ) -> (tracked lease: LeaseParts<T>)
        requires
            old(self).valid(key), old(right).id() == key.head_owner,
            !old(self).taker@.pending,
            old(self).head.tip() < old(self).taker@.peer_position,
            view.contains(old(self).taker@.view),
        ensures
            final(self).valid(key), final(right).id() == key.head_owner,
            final(right)@ == (Side { pending: true, view, ..old(right)@ }),
            lease == old(self).leased[old(self).head.tip()],
            final(self).leased == old(self).leased.remove(old(self).head.tip()),
    {
        self.taker.agree(right);
        let ghost prior = *self;
        let at = self.head.tip();
        self.tail.position_at_most_tip(self.taker@.peer_sample);
        assert(self.first() == at < self.tail.tip() <= self.end());
        let tracked lease = bounded_fifo::remove_front(&mut self.leased, at, prior.end());
        self.taker.update(right, Side { pending: true, view, ..right@ });
        prior.head.point.get_timestamp_monotonic(view, prior.taker@.view);
        prior.tail.point.get_timestamp_monotonic(view, prior.taker@.view);
        assert(self.first() == at + 1 && self.end() == prior.end());
        assert forall |ticket: int| self.first() <= ticket < self.end()
            implies #[trigger] live_entry(key, self.cells, self.leased, ticket) by {
            prior.live_cell(key, ticket);
            assert(self.leased[ticket] == prior.leased[ticket]);
        };
        assert(live_leases(key, self.cells, self.leased, self.first(), self.end()));
        assert forall |ticket: int, stamp: nat|
            #![trigger self.leased[ticket], self.tail.has(stamp)]
            self.first() <= ticket < self.end() && self.tail.has(stamp)
                && ticket < self.tail.position(stamp)
            implies self.tail.message(stamp).contains(self.leased[ticket].1@.2) by {
            prior.published_cell(key, ticket, stamp);
            assert(self.leased[ticket] == prior.leased[ticket]);
        };
        lease
    }

    /// The head release returns the already-read physical cell to the recycling side.
    pub(in crate::queues) proof fn publish_head(
        tracked &mut self, prior: Self, key: RingKey<T>, tracked owner: &mut SideRight,
        view: ThreadView,
    )
        requires
            prior.valid(key),
            *old(self) == (Self { head: old(self).head, ..prior }),
            old(self).head.next_after(prior.head, view),
            old(owner).id() == key.head_owner,
            prior.taker@.pending,
            view.contains(prior.taker@.view),
        ensures
            final(self).valid(key), final(owner).id() == key.head_owner,
            final(owner)@ == (Side { position: old(owner)@.position + 1, pending: false, view, ..old(owner)@ }),
            final(self).leased == prior.leased, final(self).cells == prior.cells,
    {
        self.taker.agree(owner);
        self.taker.update(owner, Side { position: owner@.position + 1, pending: false, view, ..owner@ });
        let ghost peer = self.returner@;
        self.head.point.get_timestamp_loc(prior.head.point, peer.view);
        prior.tail.point.get_timestamp_monotonic(view, prior.taker@.view);
        assert(self.first() == prior.first() && self.end() == prior.end());
        assert(self.head.has(peer.peer_sample));
        assert(self.head.position(peer.peer_sample) == prior.head.position(peer.peer_sample));
        assert(live_leases(key, self.cells, self.leased, self.first(), self.end()));
        assert(publications(self.tail, self.leased, self.first(), self.end()));
    }

    /// The tail release makes the staged cell visible to a covering acquire.
    pub(in crate::queues) proof fn publish_tail(
        tracked &mut self, prior: Self, key: RingKey<T>, tracked owner: &mut SideRight,
        view: ThreadView,
    )
        requires
            prior.valid(key),
            *old(self) == (Self { tail: old(self).tail, ..prior }),
            old(self).tail.next_after(prior.tail, view),
            old(owner).id() == key.tail_owner,
            prior.returner@.pending,
            view.contains(prior.returner@.view),
        ensures
            final(self).valid(key), final(owner).id() == key.tail_owner,
            final(owner)@ == (Side { position: old(owner)@.position + 1, pending: false, view, ..old(owner)@ }),
            final(self).leased == prior.leased, final(self).cells == prior.cells,
    {
        self.returner.agree(owner);
        self.returner.update(owner, Side { position: owner@.position + 1, pending: false, view, ..owner@ });
        let ghost peer = self.taker@;
        self.tail.point.get_timestamp_loc(prior.tail.point, peer.view);
        prior.head.point.get_timestamp_monotonic(view, prior.returner@.view);
        assert(self.first() == prior.first() && self.end() == prior.end());
        assert(self.tail.has(peer.peer_sample));
        assert(self.tail.position(peer.peer_sample) == prior.tail.position(peer.peer_sample));
        assert(self.tail.message(peer.peer_sample) == prior.tail.message(peer.peer_sample));
        assert(live_leases(key, self.cells, self.leased, self.first(), self.end()));
        preserve_physical(key, self.cells, prior.returner@.view, view);
        assert forall |index: usize| index < key.cells.len()
            implies #[trigger] self.cell(index).valid(key.cells[index as int])
                && view.contains(self.cell(index).last@.1) by {
            prior.allocated_cell(key, index);
            assert(prior.returner@.view.contains(prior.cell(index).last@.1));
        };
        assert forall |ticket: int, stamp: nat|
            #![trigger self.leased[ticket], self.tail.has(stamp)]
            self.first() <= ticket < self.end() && self.tail.has(stamp)
                && ticket < self.tail.position(stamp)
            implies self.tail.message(stamp).contains(self.leased[ticket].1@.2) by {
            if stamp == self.tail.stamp() {
                let index = key.index(ticket);
                assert(self.lease(ticket) == prior.lease(ticket));
                prior.live_cell(key, ticket);
                prior.allocated_cell(key, index);
                assert(index < key.cells.len());
                assert(self.cell(index).owns(self.lease(ticket)));
                assert(view.contains(self.cell(index).last@.1));
            } else {
                assert(prior.tail.has(stamp));
                assert(prior.tail.position(stamp) == self.tail.position(stamp));
                assert(prior.tail.message(stamp) == self.tail.message(stamp));
                prior.published_cell(key, ticket, stamp);
            }
        };
    }

}

pub(in crate::queues) open spec fn initial_cells<T>(
    key: RingKey<T>, cells: Map<usize, CellParts<T>>, view: ThreadView,
) -> bool {
    &&& forall|index: usize| #[trigger] cells.contains_key(index) <==> index < key.cells.len()
    &&& forall|index: usize| index < key.cells.len() ==> {
        let (point, last) = #[trigger] cells[index];
        let cell = PhysicalCell { point, last };
        &&& cell.valid(key.cells[index as int])
        &&& view.contains(cell.last@.1)
    }
}

pub(in crate::queues) proof fn open_empty_ring<T>(
    key: RingKey<T>, tracked head: CursorHistory, tracked tail: CursorHistory,
    tracked cells: Map<usize, CellParts<T>>, initial_view: ThreadView, ns: int,
) -> (tracked result: (RingInvariant<T>, SideRight, SideRight))
    requires
        key.layout(), head.valid(), tail.valid(),
        head.loc() == key.head, tail.loc() == key.tail,
        head.tip() == 0, tail.tip() == 0,
        initial_view.contains(head.message(head.stamp())),
        initial_view.contains(tail.message(tail.stamp())),
        initial_cells(key, cells, initial_view),
    ensures
        result.0.constant() == (RingKey { head_owner: result.1.id(), tail_owner: result.2.id(), ..key }),
        result.0.namespace() == ns, result.1.id() != result.2.id(),
        result.1@ == (Side { allocating: true, position: 0, peer_sample: tail.stamp(), peer_position: 0,
            pending: false, view: initial_view }),
        result.2@ == (Side { allocating: false, position: 0, peer_sample: head.stamp(), peer_position: 0,
            pending: false, view: initial_view }),
{
    let tracked (taker, take) = GhostVarAuth::new(Side {
        allocating: true,
        position: 0,
        peer_sample: tail.stamp(),
        peer_position: 0,
        pending: false,
        view: initial_view,
    });
    let tracked (returner, recycle) = GhostVarAuth::new(Side {
        allocating: false,
        position: 0,
        peer_sample: head.stamp(),
        peer_position: 0,
        pending: false,
        view: initial_view,
    });
    head.point.get_timestamp_monotonic(initial_view, head.message(head.stamp()));
    tail.point.get_timestamp_monotonic(initial_view, tail.message(tail.stamp()));
    let ghost key = RingKey { head_owner: take.id(), tail_owner: recycle.id(), ..key };
    if take.id() == recycle.id() {
        taker.agree(&recycle);
        assert(false);
    }
    let tracked state = Window { head, tail, taker, returner, cells, leased: Map::tracked_empty() };
    assert forall |ticket: int| #[trigger] state.leased.contains_key(ticket)
        <==> state.first() <= ticket < state.end() by {};
    let tracked invariant = RingInvariant::<T>::new(key, state.pack(key), ns);
    (invariant, take, recycle)
}

pub(in crate::queues) struct ReuseInterval;

impl<T> InvariantPredicate<RingKey<T>, WindowParts<T>> for ReuseInterval {
    closed spec fn inv(key: RingKey<T>, window: WindowParts<T>) -> bool { Window::from_parts(window).valid(key) }
}

pub(in crate::queues) type RingInvariant<T> = ObjectiveInvariant<RingKey<T>, WindowParts<T>, ReuseInterval>;

} // verus!
