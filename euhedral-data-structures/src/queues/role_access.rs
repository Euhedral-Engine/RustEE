// verus: proven
//! Single-role flags and the rights transferred through them.

use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::consumer_claim::{Claim, QueueClaim};
#[cfg(verus_keep_ghost)]
use super::consumer_reader::ReaderLease;
use super::consumer_reader::{PhysicalReader, ReaderEnrollment};

#[cfg(verus_keep_ghost)]
use super::consumer_claim::claim_namespace;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicHistory, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

verus! {

#[repr(transparent)]
pub(super) struct RoleFlag(QueueClaim);

#[allow(dead_code, reason = "only proofs can read the role witness")]
pub(super) tracked struct RoleRight {
    ghost cell: CellId,
    tracked claim: Claim,
}

impl RoleRight {
    pub(super) closed spec fn matches(&self, flag: &RoleFlag) -> bool {
        self.cell == flag.loc() && self.claim.id() == flag.id() && self.claim@.1 && flag.ready()
    }

    pub(super) closed spec fn required_view(&self) -> ThreadView {
        self.claim@.2
    }

    pub(super) closed spec fn stamp(&self) -> nat {
        self.claim@.0
    }

    pub(super) closed spec fn reader_id(&self) -> Option<Loc> {
        self.claim@.3
    }

    /// Carry the right alongside a live handle through an ordered handoff.
    pub(super) proof fn park(tracked self, tracked view: ViewSeen)
        -> (tracked out: (ViewAt<Self>, ViewSeen))
        requires view@.contains(self.required_view()),
        ensures
            out.0.value() == self,
            out.0.thread_view().contains(self.required_view()),
            out.1@ == out.0.thread_view(),
    {
        let tracked (parked, after) = ViewAt::new_incl(self, view);
        ThreadView::contains_trans(parked.thread_view(), view@, self.required_view());
        (parked, after)
    }

    pub(super) proof fn resume(tracked parked: ViewAt<Self>, tracked view: ViewSeen)
        -> (tracked right: Self)
        requires view@.contains(parked.thread_view()),
        ensures right == parked.value(),
    {
        parked.into_inner(view)
    }
}

type InitialRole = (Tracked<Option<RoleRight>>, Tracked<ViewSeen>);

impl RoleFlag {
    pub(super) closed spec fn id(&self) -> Loc { self.0.id() }

    pub(super) closed spec fn loc(&self) -> CellId { self.0.loc() }

    pub(super) closed spec fn namespace(&self) -> int { self.0.namespace() }

    pub(super) closed spec fn reader_head(&self) -> Option<CellId> { self.0.reader_head() }

    pub(super) open spec fn reader_role(&self) -> bool { self.reader_head().is_some() }

    pub(super) closed spec fn writer_head(&self) -> Option<CellId> { self.0.writer_head() }

    pub(super) open spec fn writer_role(&self) -> bool { self.writer_head().is_some() }

    pub(super) closed spec fn enrollment_id(&self) -> Loc { self.0.enrollment_id() }

    pub(super) closed spec fn ready(&self) -> bool { self.0.ready() }

    pub(super) closed spec fn needs_initial_reader(&self) -> bool { self.0.needs_initial_reader() }

    pub(super) closed spec fn initial_reader_view(&self) -> Option<ThreadView> { self.0.initial_reader_view() }

    pub(super) open spec fn covers_startup(&self, view: ThreadView) -> bool {
        self.initial_reader_view() matches Some(initial) ==> view.contains(initial)
    }

    #[inline(always)]
    fn new(held: bool, Ghost(reader_head): Ghost<Option<CellId>>, Ghost(defer_free): Ghost<bool>)
        -> ((flag, initialized): (Self, InitialRole))
        requires defer_free ==> !held && reader_head.is_some(),
        ensures
            flag.namespace() == claim_namespace(), flag.reader_head() == reader_head, !flag.writer_role(),
            flag.ready() == !defer_free, flag.needs_initial_reader() == defer_free,
            flag.initial_reader_view().is_none(),
            initialized_for(&flag, initialized, held),
    {
        let (claim, Tracked(initial), seen) = QueueClaim::initialize(held, Ghost(reader_head), Ghost(None), Ghost(defer_free));
        let tracked right = if held {
            Some(RoleRight { cell: claim.loc(), claim: initial.tracked_unwrap() })
        } else {
            None
        };
        (Self(claim), (Tracked(right), seen))
    }
}

pub(super) open spec fn initialized_for(flag: &RoleFlag, initial: InitialRole, held: bool) -> bool {
    &&& held == initial.0@.is_some()
    &&& held ==> initial.0@.unwrap().matches(flag) && initial.0@.unwrap().reader_id().is_none()
    &&& held ==> initial.1@@.contains(initial.0@.unwrap().required_view())
}

#[repr(C)]
pub(super) struct RoleFlags {
    producer: RoleFlag,
    consumer: RoleFlag,
}

impl RoleFlags {
    #[verifier::type_invariant]
    closed spec fn role_modes(&self) -> bool {
        &&& !self.producer.reader_role()
        &&& !self.producer.writer_role()
        &&& !self.consumer.writer_role()
        &&& self.producer.ready()
        &&& self.producer.initial_reader_view().is_none()
        &&& self.consumer.reader_role()
    }

    pub(super) closed spec fn producer_flag(&self) -> RoleFlag { self.producer }

    pub(super) closed spec fn consumer_flag(&self) -> RoleFlag { self.consumer }

    #[inline]
    pub(super) fn producer(&self) -> (flag: &RoleFlag)
        ensures *flag == self.producer_flag(), !flag.reader_role(), !flag.writer_role(), flag.ready(), flag.initial_reader_view().is_none(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        &self.producer
    }

    #[inline]
    pub(super) fn consumer(&self) -> (flag: &RoleFlag)
        ensures *flag == self.consumer_flag(), flag.reader_role(), !flag.writer_role(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        &self.consumer
    }

    #[inline(always)]
    pub(super) fn with_reader_start(
        producer_held: bool, consumer_held: bool, Ghost(head): Ghost<CellId>, Ghost(defer_free): Ghost<bool>,
    )
        -> ((flags, initial): (Self, (InitialRole, InitialRole)))
        requires defer_free ==> !consumer_held,
        ensures
            flags.producer_flag().namespace() == claim_namespace(),
            flags.consumer_flag().namespace() == claim_namespace(),
            flags.consumer_flag().reader_head() == Some(head),
            !flags.producer_flag().writer_role(), !flags.consumer_flag().writer_role(),
            flags.consumer_flag().ready() == !defer_free,
            flags.consumer_flag().needs_initial_reader() == defer_free,
            flags.consumer_flag().initial_reader_view().is_none(),
            initialized_for(&flags.producer_flag(), initial.0, producer_held),
            initialized_for(&flags.consumer_flag(), initial.1, consumer_held),
    {
        let (producer, producer_initial) = RoleFlag::new(producer_held, Ghost(None), Ghost(false));
        let (consumer, consumer_initial) = RoleFlag::new(consumer_held, Ghost(Some(head)), Ghost(defer_free));
        (Self { producer, consumer }, (producer_initial, consumer_initial))
    }

    #[inline(always)]
    pub(super) fn prepare_free_reader(
        &mut self, Ghost(head): Ghost<CellId>, Tracked(initial): Tracked<Option<PhysicalReader>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() == old(self).consumer_flag().needs_initial_reader(),
            initial matches Some(reader) ==> old(self).consumer_flag().reader_head() == Some(head)
                && !reader@.parked && reader@.at_published_head(),
            initial.is_none() ==> old(self).consumer_flag().ready(),
        ensures
            final(self).producer_flag() == old(self).producer_flag(),
            final(self).consumer_flag().ready(), !final(self).consumer_flag().needs_initial_reader(),
            final(self).consumer_flag().reader_head() == old(self).consumer_flag().reader_head(),
            final(self).consumer_flag().writer_head() == old(self).consumer_flag().writer_head(),
            final(self).consumer_flag().id() == old(self).consumer_flag().id(),
            final(self).consumer_flag().enrollment_id() == old(self).consumer_flag().enrollment_id(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(reader) ==> {
                &&& final(self).consumer_flag().initial_reader_view() == Some(reader@.seen)
                &&& receipt@.unwrap().id() == final(self).consumer_flag().enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
            },
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.consumer.0.prepare_free_reader(Ghost(head), Tracked(initial))
    }

}

/// A strong checkout that reads the latest free Release succeeds.
pub(super) proof fn checkout_reading_free_release(
    acquired: bool, observation: (UpdateData, AtomicHistory<bool>), release: StoreData,
)
    requires
        observation.0.weak == Some(false),
        observation.0.load_timestamp == release.timestamp,
        observation.0.load_message_view == release.message_view,
        observation.1.is_max_timestamp(release.timestamp),
        release.order == Ordering::Release,
        observation.1.get(release.timestamp) == Some((false, release.message_view)),
        observation.1.get(observation.0.load_timestamp) == Some((!acquired, observation.0.load_message_view)),
    ensures acquired,
{}

} // verus!

#[verus_verify]
impl RoleFlag {
    #[inline]
    #[verus_spec(acquired =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&RoleRight>>,
            Tracked(receipt): Tracked<Option<&ReaderEnrollment>> -> acquired_role: (Tracked<Option<RoleRight>>, Ghost<(UpdateData, AtomicHistory<bool>)>, Tracked<Option<ReaderLease>>)
        requires
            self.ready(), !self.writer_role(), self.covers_startup(old(view)@),
            live matches Some(right) ==> right.matches(self),
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id(),
        ensures
            acquired == acquired_role.0@.is_some(),
            live.is_some() ==> !acquired,
            acquired ==> acquired_role.0@.unwrap().matches(self),
            acquired ==> acquired_role.0@.unwrap().reader_id() == ReaderLease::reader_id(acquired_role.2@),
            acquired && receipt.is_some() ==> ReaderLease::reader_id(acquired_role.2@) == receipt.unwrap()@,
            acquired ==> acquired_role.0@.unwrap().stamp() == acquired_role.1@.0.load_timestamp + 1,
            acquired ==> final(view)@.contains(acquired_role.0@.unwrap().required_view()),
            acquired ==> final(view)@.contains(acquired_role.1@.0.load_message_view),
            (!self.reader_role() || !acquired) ==> acquired_role.2@.is_none(),
            acquired_role.2@ matches Some(reader) ==> {
                &&& reader.matches(self.id(), acquired_role.1@.0.load_timestamp + 1)
                &&& !reader.matches(self.id(), acquired_role.1@.0.load_timestamp)
                &&& reader.at_published_head()
                &&& self.reader_head() == Some(reader.head())
                &&& final(view)@.contains(reader.required_view())
            },
            acquired_role.1@.0.success_order == Ordering::Acquire,
            acquired_role.1@.0.failure_order == Some(Ordering::Relaxed),
            acquired_role.1@.0.weak == Some(false),
            acquired_role.1@.1.get(acquired_role.1@.0.load_timestamp)
                == Some((!acquired, acquired_role.1@.0.load_message_view)),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_take(&self) -> bool {
        proof_decl! {
            let tracked held = match live {
                Some(right) => Some(&right.claim),
                None => None,
            };
        }
        let (acquired, _claim, _receipt, _reader, _writer) = verus_exec_expr! {
            self.0.try_acquire(Tracked(view), Tracked(held), Tracked(receipt))
        };
        proof_decl! {
            let tracked right = if acquired {
                Some(RoleRight { cell: self.loc(), claim: _claim.get().tracked_unwrap() })
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(right), _receipt, _reader) }
        acquired
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the typed constructor supplies the physical reader"
    )]
    #[verus_spec(
        with Tracked(right): Tracked<&mut RoleRight>, Tracked(lease): Tracked<&ReaderLease>
            -> registered: Tracked<ReaderEnrollment>
        requires
            self.ready(), self.reader_role(), old(right).matches(self), old(right).reader_id().is_none(),
            lease.matches(self.id(), old(right).stamp()), lease.at_published_head(), self.reader_head() == Some(lease.head()),
        ensures
            final(right).matches(self), final(right).stamp() == old(right).stamp(),
            final(right).required_view() == old(right).required_view(),
            final(right).reader_id() == Some(lease.physical().id()),
            registered@.id() == self.enrollment_id(), registered@@ == Some(lease.physical().id()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn enroll_reader(&self) {
        let _registered =
            verus_exec_expr! { self.0.enroll_reader(Tracked(&mut right.claim), Tracked(lease)) };
        proof_with! { |= _registered }
        ()
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "enrollment only moves erased reader authority"
    )]
    #[verus_spec(
        with Tracked(initial): Tracked<Option<(RoleRight, ReaderLease)>>
            -> enrolled: Tracked<Option<(RoleRight, ReaderLease, ReaderEnrollment)>>
        requires self.ready(), initial matches Some((right, lease)) ==> {
            &&& self.reader_role() &&& right.matches(self) &&& right.reader_id().is_none()
            &&& lease.matches(self.id(), right.stamp()) &&& lease.at_published_head() &&& self.reader_head() == Some(lease.head())
        },
        ensures
            enrolled@.is_some() == initial.is_some(),
            initial matches Some((original, previous)) ==> enrolled@ matches Some((right, lease, receipt)) && {
                &&& right.matches(self) &&& right.stamp() == original.stamp()
                &&& right.required_view() == original.required_view() &&& lease == previous
                &&& right.reader_id() == Some(lease.physical().id())
                &&& receipt.id() == self.enrollment_id() &&& receipt@ == Some(lease.physical().id())
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn enroll_initial_held_reader(&self) {
        proof_decl! {
            let tracked request = if initial.is_some() {
                let tracked (right, lease) = initial.tracked_unwrap();
                Some((right.claim, lease))
            } else {
                None
            };
        }
        let _enrolled = verus_exec_expr! { self.0.enroll_initial_held_reader(Tracked(request)) };
        proof_decl! {
            let tracked enrollment = _enrolled.get();
            let tracked enrolled = if enrollment.is_some() {
                let tracked (claim, lease, receipt) = enrollment.tracked_unwrap();
                Some((RoleRight { cell: self.loc(), claim }, lease, receipt))
            } else {
                None
            };
        }
        proof_with! { |= Tracked(enrolled) }
        ()
    }

    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked consumer issuance clients authenticate the enrollment"
    )]
    #[verus_spec(
        with Tracked(right): Tracked<&RoleRight>, Tracked(receipt): Tracked<&ReaderEnrollment>
        requires self.ready(), right.matches(self), receipt.id() == self.enrollment_id(),
        ensures right.reader_id() == receipt@,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn authenticate_reader(&self) {
        verus_exec_expr! { self.0.authenticate_reader(Tracked(&right.claim), Tracked(receipt)) };
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the role witnesses to the return"
    )]
    #[verus_spec(
        with Tracked(right): Tracked<RoleRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(reader): Tracked<Option<ReaderLease>> -> released: Ghost<StoreData>
        requires
            self.ready(), !self.writer_role(), right.matches(self), old(view)@.contains(right.required_view()),
            self.reader_role() ==> ReaderLease::reader_id(reader) == right.reader_id(),
            reader matches Some(lease) ==> self.reader_role() && lease.matches(self.id(), right.stamp())
                && lease.at_published_head() && self.reader_head() == Some(lease.head())
                && old(view)@.contains(lease.required_view()),
        ensures
            released@.order == Ordering::Release,
            released@.timestamp > right.stamp(),
            released@.message_view == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self) {
        let _released = verus_exec_expr! { self.0.release(Tracked(right.claim), Tracked(view), Tracked(reader), Tracked(None)) };
        proof_with! { |= _released }
        ()
    }
}
