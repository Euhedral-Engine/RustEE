// verus: proven
//! Affine custody of the bounded single consumer's physical reader.

use super::chunk::compact_payload::ParkingReceipt;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;

verus! {

broadcast use group_thread_view_axioms;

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
pub(super) type ParkedReader = (Ghost<CellId>, (PhysicalReader, Option<ViewAt<ParkingReceipt>>));
pub(super) type EnrollmentValue = (Option<Loc>, Option<Loc>);

#[allow(dead_code, reason = "the enrollment is authenticated only by proofs")]
pub(in crate::queues) tracked struct ReaderEnrollment {
    pub(super) tracked token: GhostVar<EnrollmentValue>,
}

impl View for ReaderEnrollment {
    type V = Option<Loc>;

    closed spec fn view(&self) -> Option<Loc> { self.token@.0 }
}

impl ReaderEnrollment {
    pub(in crate::queues) closed spec fn id(&self) -> Loc { self.token.id() }
    pub(in crate::queues) closed spec fn parking_id(&self) -> Option<Loc> { self.token@.1 }

    pub(super) proof fn binding(&self)
        ensures self.id() == self.token.id(), self@ == self.token@.0, self.parking_id() == self.token@.1,
    {}
}

pub(super) open spec fn parked_reader_matches(parked: ParkedReader, flag: Loc) -> bool {
    let (reader, receipt) = parked.1;
    &&& !reader@.parked
    &&& if receipt.is_some() {
        &&& receipt.unwrap().value().matches_reader(reader, flag)
        &&& receipt.unwrap().thread_view().contains(reader@.seen)
    } else {
        reader@.at_published_head()
    }
}

#[allow(dead_code, reason = "the consumer reader custody is erased")]
pub(in crate::queues) tracked struct ReaderLease {
    ghost head: CellId,
    ghost flag: Loc,
    ghost stamp: nat,
    ghost parking_id: Option<Loc>,
    tracked reader: PhysicalReader,
    tracked parking: Option<ParkingReceipt>,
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
        self.physical()@.at_published_head() && self.parking_receipt().is_none()
    }

    pub(in crate::queues) proof fn borrow_physical(tracked &self, flag: Loc, stamp: nat)
        -> (tracked reader: &PhysicalReader)
        requires self.matches(flag, stamp),
        ensures *reader == self.physical(), reader@.seen == self.required_view(), !reader@.parked, self.flag() == flag,
    {
        &self.reader
    }

    pub(in crate::queues) closed spec fn required_view(&self) -> ThreadView { self.reader@.seen }

    pub(in crate::queues) proof fn bind(
        head: CellId, flag: Loc, stamp: nat, parking_id: Option<Loc>, tracked reader: PhysicalReader,
    ) -> (tracked lease: Self)
        requires !reader@.parked,
        ensures
            lease.head() == head, lease.physical() == reader, lease.matches(flag, stamp), lease.flag() == flag,
            lease.stamp() == stamp, lease.parking_id() == parking_id, lease.required_view() == reader@.seen,
            lease.parking_receipt().is_none(),
            lease.at_published_head() == reader@.at_published_head(),
    {
        Self { head, flag, stamp, parking_id, reader, parking: None }
    }

    pub(super) proof fn park(tracked self, flag: Loc, stamp: nat) -> (tracked out: (Ghost<CellId>, PhysicalReader))
        requires self.matches(flag, stamp), self.parking_receipt().is_none(),
        ensures
            out.0@ == self.head(), self.stamp() == stamp, out.1 == self.physical(), !out.1@.parked,
            out.1@.at_published_head() == self.at_published_head(), out.1@.seen == self.required_view(),
    {
        (Ghost(self.head), self.reader)
    }

    pub(in crate::queues) closed spec fn parking_id(&self) -> Option<Loc> { self.parking_id }

    pub(in crate::queues) closed spec fn parking_receipt(&self) -> Option<ParkingReceipt> {
        self.parking
    }

    pub(in crate::queues) proof fn borrow_parking_receipt(tracked &self) -> (tracked receipt: &ParkingReceipt)
        requires self.parking_receipt().is_some(),
        ensures *receipt == self.parking_receipt().unwrap(),
    {
        self.parking.tracked_borrow()
    }

    pub(in crate::queues) open spec fn ready_to_return(&self) -> bool {
        self.valid_for_flag(self.flag())
    }

    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) open spec fn valid_for_flag(&self, flag: Loc) -> bool {
        if self.parking_receipt().is_some() {
            let receipt = self.parking_receipt().unwrap();
            Some(receipt.id()) == self.parking_id()
                && receipt.matches_reader(self.physical(), flag) && receipt.mark().unwrap().stamp <= self.stamp()
        } else {
            self.at_published_head()
        }
    }

    pub(in crate::queues) proof fn with_parking(
        tracked self, tracked receipt: ParkingReceipt,
    ) -> (tracked lease: Self)
        requires
            self.parking_receipt().is_none(),
            receipt.matches_reader(self.physical(), self.flag()), Some(receipt.id()) == self.parking_id(),
            receipt.mark().unwrap().stamp == self.stamp(),
        ensures
            lease.physical() == self.physical(), lease.stamp() == self.stamp(),
            lease.flag() == self.flag(), lease.head() == self.head(), lease.parking_id() == self.parking_id(),
            lease.parking_receipt() == Some(receipt), lease.ready_to_return(),
            lease.matches(self.flag(), self.stamp()) == self.matches(self.flag(), self.stamp()),
            lease.required_view() == self.required_view(),
    {
        Self { head: self.head, flag: self.flag, stamp: self.stamp, parking_id: self.parking_id, reader: self.reader, parking: Some(receipt) }
    }

    pub(in crate::queues) proof fn into_reissued(
        tracked self, flag: Loc, stamp: nat,
    ) -> (tracked out: (Ghost<CellId>, PhysicalReader, ParkingReceipt))
        requires self.matches(flag, stamp), self.ready_to_return(), self.parking_receipt().is_some(),
        ensures
            out.0@ == self.head(), out.1 == self.physical(),
            Some(out.2) == self.parking_receipt(), Some(out.2.id()) == self.parking_id(),
            out.2.matches_reader(out.1, flag), out.1@.seen == self.required_view(), !out.1@.parked,
    {
        (Ghost(self.head), self.reader, self.parking.tracked_unwrap())
    }

    pub(super) proof fn from_flag(
        flag: Loc, stamp: nat, parking_id: Option<Loc>, tracked parked: ParkedReader, tracked seen: ViewSeen,
    ) -> (tracked lease: Self)
        requires
            parked_reader_matches(parked, flag),
            parked.1.1 matches Some(receipt) ==> {
                &&& Some(receipt.value().id()) == parking_id
                &&& receipt.value().mark().unwrap().stamp < stamp
                &&& seen@.contains(receipt.thread_view())
            },
        ensures
            lease.head() == parked.0@, lease.physical() == parked.1.0,
            lease.matches(flag, stamp), lease.stamp() == stamp, lease.parking_id() == parking_id, lease.ready_to_return(),
            lease.parking_receipt() == (if parked.1.1.is_some() { Some(parked.1.1.unwrap().value()) } else { None }),
            lease.parking_receipt() matches Some(receipt) ==> receipt.mark().unwrap().stamp < stamp,
            lease.required_view() == parked.1.0@.seen,
    {
        let tracked (head, (reader, parked_receipt)) = parked;
        let tracked parking = if parked_receipt.is_some() {
            Some(parked_receipt.tracked_unwrap().into_inner(seen))
        } else {
            None
        };
        Self { head: head@, flag, stamp, parking_id, reader, parking }
    }

    pub(super) proof fn into_flag(
        tracked self, flag: Loc, stamp: nat, tracked seen: ViewSeen,
    ) -> (tracked result: (ParkedReader, ViewSeen))
        requires
            self.matches(flag, stamp), self.ready_to_return(),
            seen@.contains(self.required_view()),
        ensures
            result.0.0@ == self.head(), result.0.1.0 == self.physical(),
            (if result.0.1.1.is_some() { Some(result.0.1.1.unwrap().value()) } else { None }) == self.parking_receipt(),
            parked_reader_matches(result.0, flag),
            result.0.1.1 matches Some(receipt) ==> {
                &&& receipt.value().mark().unwrap().stamp <= stamp
                &&& result.1@.contains(receipt.thread_view())
            },
            result.1@.contains(result.0.1.0@.seen),
            result.1@.contains(seen@),
    {
        let tracked (parking, received) = if self.parking.is_some() {
            let tracked (receipt, next) = ViewAt::new_incl(self.parking.tracked_unwrap(), seen);
            ThreadView::contains_trans(next@, seen@, self.reader@.seen);
            (Some(receipt), next)
        } else {
            (None, seen)
        };
        ((Ghost(self.head), (self.reader, parking)), received)
    }

    pub(super) proof fn is_stale(&self, flag: Loc, prior: nat)
        requires self.stamp() != prior,
        ensures !self.matches(flag, prior),
    {}
}

} // verus!
