// verus: proven
//! Affine custody of the bounded single consumer's physical reader.

use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;

verus! {

#[allow(dead_code, reason = "the progress is only inspected in proofs")]
pub(in crate::queues) ghost struct ReaderProgress {
    pub ticket: int,
    pub published: int,
    pub claim: Option<FrontClaim>,
    pub parked: bool,
    pub seen: ThreadView,
}

/// The exact history observed by the sole consumer before it empties the slot.
#[allow(dead_code, reason = "the claim history and timestamp erase from native Rust")]
pub(in crate::queues) ghost struct FrontClaim {
    pub slot: CellId,
    pub stamp: nat,
    pub history: ClaimedHistory,
}

#[allow(dead_code, reason = "the claim history and timestamp erase from native Rust")]
pub(in crate::queues) ghost enum ClaimedHistory {
    Tag(Ghost<AtomicPointsTo<u8>>),
    Pointer(Ghost<AtomicPointsTo<*mut u8>>),
}

impl ReaderProgress {
    pub(in crate::queues) open spec fn claimed(self) -> bool {
        self.claim.is_some()
    }

    pub(in crate::queues) open spec fn at_published_head(self) -> bool {
        !self.claimed() && self.ticket == self.published
    }
}

pub(in crate::queues) type PhysicalReader = GhostVar<ReaderProgress>;
pub(super) type ParkedReader = (Ghost<CellId>, PhysicalReader);
pub(in crate::queues) type ReaderEnrollment = GhostVar<Option<Loc>>;

#[allow(dead_code, reason = "the consumer reader custody is erased")]
pub(in crate::queues) tracked struct ReaderLease {
    ghost head: CellId,
    ghost flag: Loc,
    ghost stamp: nat,
    tracked reader: PhysicalReader,
}

impl ReaderLease {
    pub(in crate::queues) closed spec fn head(&self) -> CellId { self.head }

    pub(in crate::queues) closed spec fn physical(&self) -> PhysicalReader { self.reader }

    pub(in crate::queues) closed spec fn stamp(&self) -> nat { self.stamp }

    pub(in crate::queues) open spec fn reader_id(reader: Option<Self>) -> Option<Loc> {
        if reader.is_some() { Some(reader.unwrap().physical().id()) } else { None }
    }

    pub(in crate::queues) closed spec fn matches(&self, flag: Loc, stamp: nat) -> bool {
        self.flag == flag && self.stamp == stamp && !self.reader@.parked
    }

    pub(in crate::queues) open spec fn at_published_head(&self) -> bool {
        self.physical()@.at_published_head()
    }

    pub(in crate::queues) proof fn borrow_physical(tracked &self, flag: Loc, stamp: nat)
        -> (tracked reader: &PhysicalReader)
        requires self.matches(flag, stamp),
        ensures *reader == self.physical(), reader@.seen == self.required_view(), !reader@.parked,
    {
        &self.reader
    }

    pub(in crate::queues) closed spec fn required_view(&self) -> ThreadView { self.reader@.seen }

    pub(in crate::queues) proof fn bind(
        head: CellId, flag: Loc, stamp: nat, tracked reader: PhysicalReader,
    ) -> (tracked lease: Self)
        requires !reader@.parked,
        ensures
            lease.head() == head, lease.physical() == reader, lease.matches(flag, stamp),
            lease.stamp() == stamp, lease.required_view() == reader@.seen,
    {
        Self { head, flag, stamp, reader }
    }

    pub(super) proof fn park(tracked self, flag: Loc, stamp: nat) -> (tracked out: ParkedReader)
        requires self.matches(flag, stamp),
        ensures
            out.0@ == self.head(), self.stamp() == stamp, out.1 == self.physical(), !out.1@.parked,
            out.1@.at_published_head() == self.at_published_head(), out.1@.seen == self.required_view(),
    {
        (Ghost(self.head), self.reader)
    }

    pub(super) proof fn is_stale(&self, flag: Loc, prior: nat)
        requires self.stamp() != prior,
        ensures !self.matches(flag, prior),
    {}
}

} // verus!
