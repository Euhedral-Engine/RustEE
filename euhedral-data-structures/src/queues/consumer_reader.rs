// verus: proven
//! Affine custody of the bounded single consumer's physical reader.

use super::chunk::compact_payload::{ParkingMark, ParkingReceipt};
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
pub ghost struct ReaderProgress {
    pub(in crate::queues) ticket: int,
    pub(in crate::queues) published: int,
    pub(in crate::queues) claim: Option<FrontClaim>,
    pub(in crate::queues) loan_floor: Option<(nat, ThreadView)>,
    pub(in crate::queues) parked: bool,
    pub(in crate::queues) seen: ThreadView,
    pub(in crate::queues) taken: bool,
    pub(in crate::queues) republished: bool,
    pub(in crate::queues) front_parked: bool,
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

    pub(in crate::queues) open spec fn loaned(self) -> bool {
        self.loan_floor.is_some()
    }

    pub(in crate::queues) open spec fn at_published_head(self) -> bool {
        !self.claimed() && !self.taken && !self.loaned() && self.ticket == self.published
    }

    /// The reader before its claim on the published front: the same progress with no claim or loan.
    pub(in crate::queues) open spec fn unclaimed(self) -> ReaderProgress {
        ReaderProgress { ticket: self.published, claim: None, loan_floor: None, ..self }
    }
}

pub type PhysicalReader = GhostVar<ReaderProgress>;
pub(super) type IdleParking = GhostVar<Option<ParkingMark>>;
pub(super) type ParkedReader = (
    (Ghost<CellId>, Option<IdleParking>),
    (PhysicalReader, Option<ViewAt<ParkingReceipt>>),
);
pub(super) type EnrollmentValue = (Option<Loc>, Option<Loc>);

#[allow(dead_code, reason = "the enrollment is authenticated only by proofs")]
pub tracked struct ReaderEnrollment {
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

pub(super) open spec fn parked_reader_matches(parked: ParkedReader, flag: Loc, parking_id: Option<Loc>) -> bool {
    let (reader, receipt) = parked.1;
    &&& !reader@.parked
    &&& !reader@.loaned()
    &&& !reader@.taken
    &&& parked.0.1 matches Some(idle) ==> idle@.is_none() && Some(idle.id()) == parking_id && receipt.is_none()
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

    pub closed spec fn physical(&self) -> PhysicalReader { self.reader }

    pub(in crate::queues) closed spec fn stamp(&self) -> nat { self.stamp }

    pub(in crate::queues) open spec fn reader_id(reader: Option<Self>) -> Option<Loc> {
        if reader.is_some() { Some(reader.unwrap().physical().id()) } else { None }
    }

    pub(in crate::queues) closed spec fn matches(&self, flag: Loc, stamp: nat) -> bool {
        self.flag == flag && self.stamp == stamp && !self.reader@.parked
    }

    pub(in crate::queues) open spec fn at_published_head(&self) -> bool {
        self.physical()@.at_published_head()
            && (self.parking_receipt() matches Some(receipt) ==> receipt.mark().is_none())
    }

    pub(in crate::queues) proof fn borrow_physical(tracked &self, flag: Loc, stamp: nat)
        -> (tracked reader: &PhysicalReader)
        requires self.matches(flag, stamp),
        ensures *reader == self.physical(), reader@.seen == self.required_view(), !reader@.parked, self.flag() == flag,
    {
        &self.reader
    }

    pub closed spec fn required_view(&self) -> ThreadView { self.reader@.seen }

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

    pub(super) proof fn park(tracked self, flag: Loc, stamp: nat)
        -> (tracked out: (Ghost<CellId>, PhysicalReader, Option<ParkingReceipt>))
        requires self.matches(flag, stamp), self.at_published_head(), self.ready_to_return(),
        ensures
            out.0@ == self.head(), self.flag() == flag, self.stamp() == stamp,
            out.1 == self.physical(), !out.1@.parked,
            out.1@.at_published_head(), out.1@.seen == self.required_view(),
            out.2 == self.parking_receipt(),
            out.2 matches Some(idle) ==> idle.mark().is_none() && Some(idle.id()) == self.parking_id(),
    {
        (Ghost(self.head), self.reader, self.parking)
    }

    pub(in crate::queues) proof fn with_idle(tracked self, tracked idle: Option<ParkingReceipt>) -> (tracked lease: Self)
        requires
            self.parking_receipt().is_none(), self.at_published_head(),
            idle matches Some(receipt) ==> receipt.mark().is_none() && Some(receipt.id()) == self.parking_id(),
        ensures
            lease.physical() == self.physical(), lease.stamp() == self.stamp(),
            lease.flag() == self.flag(), lease.head() == self.head(), lease.parking_id() == self.parking_id(),
            lease.parking_receipt() == idle, lease.at_published_head(), lease.ready_to_return(),
            lease.matches(self.flag(), self.stamp()) == self.matches(self.flag(), self.stamp()),
            lease.required_view() == self.required_view(),
    {
        Self { head: self.head, flag: self.flag, stamp: self.stamp, parking_id: self.parking_id, reader: self.reader, parking: idle }
    }

    pub(in crate::queues) proof fn with_held_idle(tracked self, tracked idle: Option<ParkingReceipt>) -> (tracked lease: Self)
        requires
            self.parking_receipt().is_none(), self.physical()@.loaned(), !self.physical()@.taken,
            idle matches Some(receipt) ==> receipt.mark().is_none() && Some(receipt.id()) == self.parking_id(),
        ensures
            lease.physical() == self.physical(), lease.stamp() == self.stamp(),
            lease.flag() == self.flag(), lease.head() == self.head(), lease.parking_id() == self.parking_id(),
            lease.parking_receipt() == idle, lease.held_idle_valid(),
            lease.matches(self.flag(), self.stamp()) == self.matches(self.flag(), self.stamp()),
            lease.required_view() == self.required_view(),
    {
        Self { head: self.head, flag: self.flag, stamp: self.stamp, parking_id: self.parking_id, reader: self.reader, parking: idle }
    }

    /// A lease whose reader is lent out keeps only an idle parking receipt.
    pub(in crate::queues) open spec fn held_idle_valid(&self) -> bool {
        &&& self.physical()@.loaned()
        &&& !self.physical()@.taken
        &&& self.parking_receipt() matches Some(receipt) ==> {
            &&& receipt.mark().is_none()
            &&& Some(receipt.id()) == self.parking_id()
        }
    }

    /// Opens a lease whose reader is lent out, so the reader can be advanced again.
    pub(in crate::queues) proof fn into_held(tracked self, flag: Loc, stamp: nat)
        -> (tracked out: (Ghost<CellId>, PhysicalReader, Option<ParkingReceipt>))
        requires self.matches(flag, stamp), self.held_idle_valid(),
        ensures
            out.0@ == self.head(), out.1 == self.physical(), out.2 == self.parking_receipt(),
            out.2 matches Some(receipt) ==> receipt.mark().is_none() && Some(receipt.id()) == self.parking_id(),
            out.1@.loaned(), !out.1@.parked, !out.1@.taken, out.1@.seen == self.required_view(),
            self.flag() == flag, self.stamp() == stamp,
    {
        (Ghost(self.head), self.reader, self.parking)
    }

    pub(in crate::queues) closed spec fn parking_id(&self) -> Option<Loc> { self.parking_id }

    pub(in crate::queues) open spec fn returned_mark(reader: Option<Self>) -> Option<ParkingMark> {
        if reader.is_some() && reader.unwrap().parking_receipt().is_some() {
            reader.unwrap().parking_receipt().unwrap().mark()
        } else { None }
    }

    pub(in crate::queues) closed spec fn parking_receipt(&self) -> Option<ParkingReceipt> {
        self.parking
    }

    pub(in crate::queues) proof fn borrow_parking_receipt(tracked &self) -> (tracked receipt: &ParkingReceipt)
        requires self.parking_receipt().is_some(),
        ensures *receipt == self.parking_receipt().unwrap(),
    {
        self.parking.tracked_borrow()
    }

    /// A lease the reader of a handle can park its held front with: the handle's flag and stamp,
    /// a lent-out reader, an idle parking receipt and the given parking identity.
    pub closed spec fn held_parkable(&self, flag: Loc, stamp: nat, parking: Option<Loc>) -> bool {
        &&& self.matches(flag, stamp)
        &&& self.held_idle_valid()
        &&& self.parking_receipt().is_some()
        &&& self.parking_id() == parking
    }

    pub(in crate::queues) proof fn held_parkable_is(&self, flag: Loc, stamp: nat, parking: Option<Loc>)
        ensures
            self.held_parkable(flag, stamp, parking) == (
                self.matches(flag, stamp) && self.held_idle_valid()
                && self.parking_receipt().is_some() && self.parking_id() == parking
            ),
    {}

    /// A lease handed back with a parked front: ready to return at the flag and stamp, holding a
    /// marked receipt that names its reader's claimed front and the stamp it was parked at.
    pub closed spec fn parked_ready(&self, flag: Loc, stamp: nat) -> bool {
        &&& self.matches(flag, stamp)
        &&& self.ready_to_return()
        &&& self.parking_receipt() matches Some(receipt) && receipt.matches_reader(self.physical(), flag)
            && receipt.mark().unwrap().stamp == stamp
    }

    pub(in crate::queues) proof fn parked_ready_is(&self, flag: Loc, stamp: nat)
        ensures
            self.parked_ready(flag, stamp) == (
                self.matches(flag, stamp) && self.ready_to_return()
                && (self.parking_receipt() matches Some(receipt) && receipt.matches_reader(self.physical(), flag)
                    && receipt.mark().unwrap().stamp == stamp)
            ),
    {}

    /// The same lease after parking: head, stamp, parking identity, reader, its published ticket
    /// and its claim unchanged.
    pub closed spec fn same_lease(&self, other: &ReaderLease) -> bool {
        &&& self.head() == other.head()
        &&& self.stamp() == other.stamp()
        &&& self.parking_id() == other.parking_id()
        &&& self.physical().id() == other.physical().id()
        &&& self.physical()@.published == other.physical()@.published
        &&& self.physical()@.claim == other.physical()@.claim
    }

    pub(in crate::queues) proof fn same_lease_is(&self, other: &ReaderLease)
        ensures
            self.same_lease(other) == (
                self.head() == other.head() && self.stamp() == other.stamp()
                && self.parking_id() == other.parking_id() && self.physical().id() == other.physical().id()
                && self.physical()@.published == other.physical()@.published
                && self.physical()@.claim == other.physical()@.claim
            ),
    {}

    pub(in crate::queues) open spec fn ready_to_return(&self) -> bool {
        &&& !self.physical()@.loaned()
        &&& !self.physical()@.taken
        &&& self.valid_for_flag(self.flag())
    }

    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) open spec fn valid_for_flag(&self, flag: Loc) -> bool {
        if self.parking_receipt().is_some() {
            let receipt = self.parking_receipt().unwrap();
            Some(receipt.id()) == self.parking_id()
                && if receipt.mark().is_some() {
                    receipt.matches_reader(self.physical(), flag) && receipt.mark().unwrap().stamp <= self.stamp()
                } else {
                    self.at_published_head()
                }
        } else {
            self.at_published_head()
        }
    }

    pub(in crate::queues) proof fn with_parking(
        tracked self, tracked receipt: ParkingReceipt,
    ) -> (tracked lease: Self)
        requires
            self.parking_receipt().is_none(), !self.physical()@.loaned(), !self.physical()@.taken,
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
            self.parking_receipt().unwrap().mark().is_some(),
        ensures
            out.0@ == self.head(), out.1 == self.physical(),
            Some(out.2) == self.parking_receipt(), Some(out.2.id()) == self.parking_id(),
            out.2.matches_reader(out.1, flag), out.1@.seen == self.required_view(), !out.1@.parked,
            self.flag() == flag, self.stamp() == stamp,
    {
        (Ghost(self.head), self.reader, self.parking.tracked_unwrap())
    }

    pub(super) proof fn from_flag(
        flag: Loc, stamp: nat, parking_id: Option<Loc>, tracked parked: ParkedReader, tracked seen: ViewSeen,
    ) -> (tracked lease: Self)
        requires
            parked_reader_matches(parked, flag, parking_id),
            parked.1.1 matches Some(receipt) ==> {
                &&& Some(receipt.value().id()) == parking_id
                &&& receipt.value().mark().unwrap().stamp < stamp
                &&& seen@.contains(receipt.thread_view())
            },
        ensures
            lease.head() == parked.0.0@, lease.physical() == parked.1.0,
            lease.matches(flag, stamp), lease.stamp() == stamp, lease.parking_id() == parking_id, lease.ready_to_return(),
            lease.parking_receipt() == (if parked.1.1.is_some() {
                Some(parked.1.1.unwrap().value())
            } else if parked.0.1.is_some() {
                Some(ParkingReceipt::from_idle_value(parked.0.1.unwrap()))
            } else { None }),
            lease.parking_receipt() matches Some(receipt)
                ==> receipt.mark().is_some() ==> receipt.mark().unwrap().stamp < stamp
                    && receipt.matches_reader(lease.physical(), flag),
            lease.required_view() == parked.1.0@.seen,
    {
        let tracked ((head, idle), (reader, parked_receipt)) = parked;
        let tracked parking = if parked_receipt.is_some() {
            Some(parked_receipt.tracked_unwrap().into_inner(seen))
        } else if idle.is_some() {
            Some(ParkingReceipt::from_idle(idle.tracked_unwrap()))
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
            result.0.0.0@ == self.head(), result.0.1.0 == self.physical(),
            (if result.0.1.1.is_some() {
                Some(result.0.1.1.unwrap().value())
            } else if result.0.0.1.is_some() {
                Some(ParkingReceipt::from_idle_value(result.0.0.1.unwrap()))
            } else { None }) == self.parking_receipt(),
            Self::returned_mark(Some(self)) == if result.0.1.1.is_some() {
                result.0.1.1.unwrap().value().mark()
            } else { None },
            parked_reader_matches(result.0, flag, self.parking_id()),
            result.0.1.1 matches Some(receipt) ==> {
                &&& receipt.value().mark().unwrap().stamp <= stamp
                &&& result.1@.contains(receipt.thread_view())
            },
            result.1@.contains(result.0.1.0@.seen),
            result.1@.contains(seen@),
    {
        let tracked (idle, parking, received) = if self.parking.is_some() {
            let tracked token = self.parking.tracked_unwrap();
            if token.mark().is_some() {
                let tracked (receipt, next) = ViewAt::new_incl(token, seen);
                ThreadView::contains_trans(next@, seen@, self.reader@.seen);
                (None, Some(receipt), next)
            } else {
                (Some(token.into_idle()), None, seen)
            }
        } else {
            (None, None, seen)
        };
        (((Ghost(self.head), idle), (self.reader, parking)), received)
    }

    pub(in crate::queues) proof fn into_spsc(tracked self, flag: Loc, stamp: nat)
        -> (tracked out: (Ghost<CellId>, PhysicalReader, Option<ParkingReceipt>))
        requires self.matches(flag, stamp),
        ensures
            out.0@ == self.head(), out.1 == self.physical(), !out.1@.parked,
            out.1@.seen == self.required_view(), out.2 == self.parking_receipt(),
            self.flag() == flag, self.stamp() == stamp,
    {
        (Ghost(self.head), self.reader, self.parking)
    }

    pub(in crate::queues) proof fn from_spsc(
        head: CellId, flag: Loc, stamp: nat, parking_id: Option<Loc>,
        tracked reader: PhysicalReader, tracked parking: Option<ParkingReceipt>,
    ) -> (tracked lease: Self)
        requires !reader@.parked,
        ensures
            lease.head() == head, lease.physical() == reader, lease.matches(flag, stamp),
            lease.flag() == flag, lease.stamp() == stamp, lease.parking_id() == parking_id,
            lease.required_view() == reader@.seen, lease.parking_receipt() == parking,
    {
        Self { head, flag, stamp, parking_id, reader, parking }
    }

    pub(super) proof fn is_stale(&self, flag: Loc, prior: nat)
        requires self.stamp() != prior,
        ensures !self.matches(flag, prior),
    {}

    pub(in crate::queues) proof fn into_plain_physical(tracked self, flag: Loc, stamp: nat)
        -> (tracked reader: PhysicalReader)
        requires
            self.matches(flag, stamp),
            self.parking_id().is_none(),
            self.parking_receipt().is_none(),
        ensures
            reader == self.physical(),
            !reader@.parked,
            reader@.seen == self.required_view(),
    {
        self.reader
    }

    pub(super) proof fn rebind_head(tracked self, flag: Loc, stamp: nat, head: CellId) -> (tracked lease: Self)
        requires self.matches(flag, stamp),
        ensures
            lease.head() == head,
            lease.physical() == self.physical(),
            lease.flag() == self.flag(),
            lease.stamp() == self.stamp(),
            lease.parking_id() == self.parking_id(),
            lease.parking_receipt() == self.parking_receipt(),
            lease.matches(flag, stamp),
            lease.ready_to_return() == self.ready_to_return(),
            lease.required_view() == self.required_view(),
    {
        Self { head, flag: self.flag, stamp: self.stamp, parking_id: self.parking_id, reader: self.reader, parking: self.parking }
    }
}

} // verus!
