// verus: proven
//! Single-role flags and the rights transferred through them.

use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::prelude::*;

use super::ReleaseObservation;
#[cfg(verus_keep_ghost)]
use super::WriterLease;
use super::WriterState;
use super::consumer_claim::teardown::FreeRoles;
use super::consumer_claim::{Checkout, Claim, QueueClaim};
#[cfg(verus_keep_ghost)]
use super::consumer_claim::{FlagRefused, FlagReleased};
#[cfg(verus_keep_ghost)]
use super::consumer_reader::ReaderLease;
use super::consumer_reader::{PhysicalReader, ReaderEnrollment};
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::consumer_claim::claim_namespace;
#[cfg(verus_keep_ghost)]
use super::consumer_claim::teardown::withdrawn;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicHistory, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::resource::Loc;

verus! {

#[repr(transparent)]
pub(super) struct RoleFlag(QueueClaim);

#[allow(dead_code, reason = "only proofs can read the role witness")]
pub tracked struct RoleRight {
    ghost cell: CellId,
    ghost writer_role: bool,
    tracked claim: Claim,
    tracked read: Option<ReleaseObservation>,
}

impl RoleRight {
    pub(super) closed spec fn matches(&self, flag: &RoleFlag) -> bool {
        self.cell == flag.loc() && self.claim.id() == flag.id() && self.claim@.1 && flag.ready()
            && self.writer_role == flag.writer_role()
    }

    pub(super) closed spec fn checked_out(&self, flag: &RoleFlag, reader: Option<ReaderLease>) -> bool {
        &&& self.matches(flag)
        &&& self.read matches Some(read) && {
            &&& read.instance_id() == flag.release_history()
            &&& read.element().0 + 1 == self.stamp()
            &&& read.element().1@.0 matches Some(mark) ==> (reader matches Some(lease) && {
                &&& lease.matches(flag.id(), self.stamp())
                &&& lease.parking_receipt() matches Some(kept) && kept.mark() == Some(mark)
                    && kept.matches_reader(lease.physical(), flag.id())
            })
            &&& read.element().1@.1 matches Some((ticket, held, ready)) ==> (reader matches Some(lease) && {
                let h = lease.physical()@.front_parked
                    || (lease.parking_receipt() matches Some(kept) && kept.mark().is_some());
                &&& lease.matches(flag.id(), self.stamp())
                &&& lease.physical()@.published == ticket
                &&& h == held
                &&& (h || lease.physical()@.republished) == ready
            })
        }
    }

    /// A checkout resumes the writer that was parked by the release it actually read.
    pub(super) closed spec fn resumed_writer(&self, flag: &RoleFlag, writer: Option<WriterLease>) -> bool {
        self.read matches Some(read) && {
            &&& read.instance_id() == flag.release_history()
            &&& read.element().0 + 1 == self.stamp()
            &&& read.element().1@.2 matches Some(end) ==> (writer matches Some(lease)
                && lease.progress().writer()@.end == end)
        }
    }

    pub(super) proof fn received_writer_release(
        tracked &self, flag: &RoleFlag, writer: Option<WriterLease>, tracked release: &FlagReleased,
    )
        requires
            self.resumed_writer(flag, writer),
            release.history() == flag.release_history(),
            release.store().timestamp + 1 == self.stamp(),
            release.writer_end().is_some(),
        ensures writer matches Some(lease) && lease.progress().writer()@.end == release.writer_end().unwrap(),
    {
        release.agrees(self.read.tracked_borrow());
    }

    pub(super) proof fn received_release(
        tracked &self, flag: &RoleFlag, reader: Option<ReaderLease>, tracked release: &FlagReleased,
    )
        requires
            self.checked_out(flag, reader),
            release.history() == flag.release_history(),
            release.store().timestamp + 1 == self.stamp(), release.parked().is_some(),
        ensures reader matches Some(lease) && {
            let mark = release.parked().unwrap();
            &&& lease.matches(flag.id(), self.stamp())
            &&& lease.parking_receipt() matches Some(kept) && kept.mark() == Some(mark)
            &&& lease.physical().id() == mark.reader && mark.flag == flag.id()
            &&& lease.physical()@.published == mark.ticket
            &&& lease.physical()@.claim == Some(mark.claim)
            &&& lease.physical()@.seen == mark.seen
        },
    {
        release.agrees(self.read.tracked_borrow());
    }

    pub(super) proof fn received_spsc_release(
        tracked &self, flag: &RoleFlag, reader: Option<ReaderLease>, tracked release: &FlagReleased,
    )
        requires
            self.checked_out(flag, reader),
            release.history() == flag.release_history(),
            release.store().timestamp + 1 == self.stamp(),
            release.spsc_progress().is_some(),
        ensures reader matches Some(lease) && {
            let (ticket, held, ready) = release.spsc_progress().unwrap();
            let h = lease.physical()@.front_parked
                || (lease.parking_receipt() matches Some(kept) && kept.mark().is_some());
            &&& lease.matches(flag.id(), self.stamp())
            &&& lease.physical()@.published == ticket
            &&& h == held
            &&& (h || lease.physical()@.republished) == ready
        },
    {
        release.agrees(self.read.tracked_borrow());
    }

    pub(super) closed spec fn required_view(&self) -> ThreadView {
        self.claim@.2
    }

    pub(super) closed spec fn stamp(&self) -> nat {
        self.claim@.0
    }

    pub(super) closed spec fn reader_id(&self) -> Option<Loc> {
        if self.writer_role { None } else { self.claim@.3 }
    }

    pub(super) closed spec fn parking_id(&self) -> Option<Loc> { self.claim@.4 }

    pub(super) closed spec fn writer_id(&self) -> Option<Loc> {
        if self.writer_role { self.claim@.3 } else { None }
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

    pub(super) closed spec fn checkout_id(&self) -> Loc { self.0.checkout_id() }

    pub(super) closed spec fn release_history(&self) -> InstanceId { self.0.release_history() }

    pub(super) closed spec fn loc(&self) -> CellId { self.0.loc() }

    pub(super) closed spec fn namespace(&self) -> int { self.0.namespace() }

    pub(super) closed spec fn reader_head(&self) -> Option<CellId> { self.0.reader_head() }

    pub(super) open spec fn reader_role(&self) -> bool { self.reader_head().is_some() }

    pub(super) closed spec fn writer_head(&self) -> Option<CellId> { self.0.writer_head() }

    pub(super) open spec fn writer_role(&self) -> bool { self.writer_head().is_some() }

    pub(super) closed spec fn enrollment_id(&self) -> Loc { self.0.enrollment_id() }

    pub(super) closed spec fn ready(&self) -> bool { self.0.ready() && !self.0.monotonic_reader() }

    pub(super) closed spec fn needs_initial_reader(&self) -> bool { self.0.needs_initial_reader() }

    pub(super) closed spec fn initial_reader_view(&self) -> Option<ThreadView> { self.0.initial_reader_view() }

    pub(super) closed spec fn needs_initial_writer(&self) -> bool { self.0.needs_initial_writer() }

    pub(super) closed spec fn initial_writer_start(&self) -> Option<(nat, ThreadView)> { self.0.initial_writer_start() }

    pub(super) closed spec fn initial_free_view(&self) -> Option<ThreadView> { self.0.initial_free_view() }

    pub(super) open spec fn covers_startup(&self, view: ThreadView) -> bool {
        self.initial_reader_view() matches Some(initial) ==> view.contains(initial)
    }

    #[allow(dead_code, reason = "used by Verus role-access proof clients")]
    #[inline(always)]
    fn new(
        held: bool, Ghost(reader_head): Ghost<Option<CellId>>, Ghost(writer_head): Ghost<Option<CellId>>,
        Ghost(defer_free): Ghost<bool>,
    )
        -> ((flag, initialized, access): (Self, InitialRole, Tracked<Checkout>))
        requires
            reader_head.is_some() ==> writer_head.is_none(),
            defer_free ==> !held && (reader_head.is_some() || writer_head.is_some()),
        ensures
            flag.namespace() == claim_namespace(), flag.reader_head() == reader_head, flag.writer_head() == writer_head,
            access@.id() == flag.checkout_id(), access@@.is_none(),
            flag.ready() == !defer_free,
            flag.needs_initial_reader() == (defer_free && reader_head.is_some()),
            flag.needs_initial_writer() == (defer_free && writer_head.is_some()),
            flag.initial_writer_start().is_none(),
            flag.initial_reader_view().is_none(),
            initialized_for(&flag, initialized, held),
    {
        let (claim, Tracked(initial), seen, access) = QueueClaim::initialize(held, Ghost(reader_head), Ghost(writer_head), Ghost(defer_free));
        let tracked right = if held {
            Some(RoleRight { read: None, cell: claim.loc(), writer_role: writer_head.is_some(), claim: initial.tracked_unwrap() })
        } else {
            None
        };
        (Self(claim), (Tracked(right), seen), access)
    }

    #[inline(always)]
    fn new_covered(
        held: bool, Ghost(reader_head): Ghost<Option<CellId>>, Ghost(writer_head): Ghost<Option<CellId>>,
        Ghost(defer_free): Ghost<bool>, Tracked(covering): Tracked<ViewSeen>,
    )
        -> ((flag, initialized, access): (Self, InitialRole, Tracked<Checkout>))
        requires
            reader_head.is_some() ==> writer_head.is_none(),
            defer_free ==> !held && (reader_head.is_some() || writer_head.is_some()),
        ensures
            flag.namespace() == claim_namespace(), flag.reader_head() == reader_head, flag.writer_head() == writer_head,
            access@.id() == flag.checkout_id(), access@@.is_none(),
            flag.ready() == !defer_free,
            flag.needs_initial_reader() == (defer_free && reader_head.is_some()),
            flag.needs_initial_writer() == (defer_free && writer_head.is_some()),
            flag.initial_writer_start().is_none(),
            flag.initial_reader_view().is_none(),
            initialized.1@@.contains(covering@),
            defer_free ==> (flag.initial_free_view() matches Some(v) && v.contains(covering@)),
            initialized_for(&flag, initialized, held),
    {
        let (claim, Tracked(initial), seen, access) = QueueClaim::initialize_covered(
            held, Ghost(reader_head), Ghost(writer_head), Ghost(defer_free), Tracked(covering),
        );
        let tracked right = if held {
            Some(RoleRight { read: None, cell: claim.loc(), writer_role: writer_head.is_some(), claim: initial.tracked_unwrap() })
        } else {
            None
        };
        (Self(claim), (Tracked(right), seen), access)
    }
}

pub(super) open spec fn initialized_for(flag: &RoleFlag, initial: InitialRole, held: bool) -> bool {
    &&& held == initial.0@.is_some()
    &&& held ==> initial.0@.unwrap().matches(flag) && initial.0@.unwrap().reader_id().is_none() && initial.0@.unwrap().writer_id().is_none()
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
        &&& !self.consumer.writer_role()
        &&& !self.producer.writer_role() ==> self.producer.ready() && self.producer.initial_reader_view().is_none()
        &&& self.consumer.reader_role()
    }

    pub(super) closed spec fn producer_flag(&self) -> RoleFlag { self.producer }

    pub(super) closed spec fn consumer_flag(&self) -> RoleFlag { self.consumer }

    #[inline]
    pub(super) fn producer(&self) -> (flag: &RoleFlag)
        ensures *flag == self.producer_flag(), !flag.reader_role(),
            !flag.writer_role() ==> flag.ready() && flag.initial_reader_view().is_none(),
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

    #[allow(dead_code, reason = "used by Core::new and Verus role-access proof clients")]
    #[inline(always)]
    pub(super) fn with_role_start(
        producer_held: bool, consumer_held: bool, Ghost(head): Ghost<CellId>, Ghost(attach_writer): Ghost<bool>,
        Ghost(defer_reader): Ghost<bool>, Ghost(defer_writer): Ghost<bool>,
    ) -> ((flags, initial, access): (Self, (InitialRole, InitialRole), Tracked<Checkout>))
        requires defer_reader ==> !consumer_held, defer_writer ==> attach_writer && !producer_held,
        ensures
            flags.producer_flag().namespace() == claim_namespace(),
            access@.id() == flags.consumer_flag().checkout_id(), access@@.is_none(),
            flags.consumer_flag().namespace() == claim_namespace(),
            flags.consumer_flag().reader_head() == Some(head),
            !flags.consumer_flag().writer_role(),
            flags.producer_flag().writer_head() == if attach_writer { Some(head) } else { None },
            flags.producer_flag().ready() == !defer_writer,
            flags.producer_flag().needs_initial_writer() == defer_writer,
            flags.producer_flag().initial_writer_start().is_none(),
            flags.producer_flag().initial_reader_view().is_none(),
            flags.consumer_flag().ready() == !defer_reader,
            flags.consumer_flag().needs_initial_reader() == defer_reader,
            flags.consumer_flag().initial_reader_view().is_none(),
            initialized_for(&flags.producer_flag(), initial.0, producer_held),
            initialized_for(&flags.consumer_flag(), initial.1, consumer_held),
    {
        let (producer, producer_initial, _) = RoleFlag::new(
            producer_held, Ghost(None), Ghost(if attach_writer { Some(head) } else { None }), Ghost(defer_writer));
        let (consumer, consumer_initial, access) = RoleFlag::new(consumer_held, Ghost(Some(head)), Ghost(None), Ghost(defer_reader));
        (Self { producer, consumer }, (producer_initial, consumer_initial), access)
    }

    #[inline(always)]
    pub(super) fn with_covered_role_start(
        producer_held: bool, consumer_held: bool, Ghost(head): Ghost<CellId>, Ghost(attach_writer): Ghost<bool>,
        Ghost(defer_reader): Ghost<bool>, Ghost(defer_writer): Ghost<bool>, Tracked(covering): Tracked<ViewSeen>,
    ) -> ((flags, initial, access): (Self, (InitialRole, InitialRole), Tracked<Checkout>))
        requires defer_reader ==> !consumer_held, defer_writer ==> attach_writer && !producer_held,
        ensures
            flags.producer_flag().namespace() == claim_namespace(),
            access@.id() == flags.consumer_flag().checkout_id(), access@@.is_none(),
            flags.consumer_flag().namespace() == claim_namespace(),
            flags.consumer_flag().reader_head() == Some(head),
            !flags.consumer_flag().writer_role(),
            flags.producer_flag().writer_head() == if attach_writer { Some(head) } else { None },
            flags.producer_flag().ready() == !defer_writer,
            flags.producer_flag().needs_initial_writer() == defer_writer,
            flags.producer_flag().initial_writer_start().is_none(),
            flags.producer_flag().initial_reader_view().is_none(),
            defer_writer ==> (flags.producer_flag().initial_free_view() matches Some(v) && v.contains(covering@)),
            flags.consumer_flag().ready() == !defer_reader,
            flags.consumer_flag().needs_initial_reader() == defer_reader,
            flags.consumer_flag().initial_reader_view().is_none(),
            defer_reader ==> (flags.consumer_flag().initial_free_view() matches Some(v) && v.contains(covering@)),
            initial.0.1@@.contains(covering@),
            initial.1.1@@.contains(covering@),
            initialized_for(&flags.producer_flag(), initial.0, producer_held),
            initialized_for(&flags.consumer_flag(), initial.1, consumer_held),
    {
        let (producer, producer_initial, _) = RoleFlag::new_covered(
            producer_held, Ghost(None), Ghost(if attach_writer { Some(head) } else { None }),
            Ghost(defer_writer), Tracked(covering),
        );
        let (consumer, consumer_initial, access) = RoleFlag::new_covered(
            consumer_held, Ghost(Some(head)), Ghost(None), Ghost(defer_reader), Tracked(covering),
        );
        (Self { producer, consumer }, (producer_initial, consumer_initial), access)
    }

    #[inline(always)]
    pub(super) fn prepare_free_reader_covered(
        &mut self, Ghost(head): Ghost<CellId>, Tracked(initial): Tracked<Option<PhysicalReader>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() ==> old(self).consumer_flag().needs_initial_reader(),
            initial matches Some(reader) ==> old(self).consumer_flag().reader_head() == Some(head)
                && !reader@.parked && reader@.at_published_head()
                && (old(self).consumer_flag().initial_free_view() matches Some(v) && v.contains(reader@.seen)),
        ensures
            final(self).producer_flag() == old(self).producer_flag(),
            initial.is_some() ==> final(self).consumer_flag().ready()
                && !final(self).consumer_flag().needs_initial_reader()
                && final(self).consumer_flag().initial_reader_view().is_none(),
            final(self).consumer_flag().reader_head() == old(self).consumer_flag().reader_head(),
            final(self).consumer_flag().writer_head() == old(self).consumer_flag().writer_head(),
            final(self).consumer_flag().id() == old(self).consumer_flag().id(),
            final(self).consumer_flag().checkout_id() == old(self).consumer_flag().checkout_id(),
            final(self).consumer_flag().enrollment_id() == old(self).consumer_flag().enrollment_id(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(reader) ==> {
                &&& receipt@.unwrap().id() == final(self).consumer_flag().enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
                &&& receipt@.unwrap().parking_id().is_none()
            },
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.consumer.0.prepare_free_reader_covered(Ghost(head), Tracked(initial))
    }

    #[inline(always)]
    pub(super) fn prepare_free_writer_covered(
        &mut self, Tracked(initial): Tracked<Option<ViewAt<WriterState>>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() ==> old(self).producer_flag().needs_initial_writer(),
            initial matches Some(writer) ==> {
                &&& writer.value().valid()
                &&& old(self).producer_flag().writer_head() == Some(writer.value().head())
                &&& writer.thread_view().contains(writer.value().required_view())
                &&& (old(self).producer_flag().initial_free_view() matches Some(v) && v.contains(writer.thread_view()))
            },
        ensures
            final(self).consumer_flag() == old(self).consumer_flag(),
            initial.is_some() ==> final(self).producer_flag().ready()
                && !final(self).producer_flag().needs_initial_writer()
                && final(self).producer_flag().initial_writer_start().is_none()
                && final(self).producer_flag().initial_reader_view().is_none(),
            final(self).producer_flag().writer_head() == old(self).producer_flag().writer_head(),
            final(self).producer_flag().id() == old(self).producer_flag().id(),
            final(self).producer_flag().enrollment_id() == old(self).producer_flag().enrollment_id(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(writer) ==> {
                &&& receipt@.unwrap().id() == final(self).producer_flag().enrollment_id()
                &&& receipt@.unwrap()@ == Some(writer.value().writer().id())
            },
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.producer.0.prepare_free_writer_covered(Tracked(initial))
    }

    #[inline(always)]
    pub(super) fn prepare_free_reader(
        &mut self, Ghost(head): Ghost<CellId>, Ghost(parking_id): Ghost<Option<Loc>>, Tracked(initial): Tracked<Option<PhysicalReader>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() == old(self).consumer_flag().needs_initial_reader(),
            initial matches Some(reader) ==> old(self).consumer_flag().reader_head() == Some(head)
                && !reader@.parked && reader@.at_published_head(),
            initial.is_none() ==> old(self).consumer_flag().ready()
                && old(self).consumer_flag().initial_reader_view().is_none(),
        ensures
            final(self).producer_flag() == old(self).producer_flag(),
            final(self).consumer_flag().ready(), !final(self).consumer_flag().needs_initial_reader(),
            final(self).consumer_flag().reader_head() == old(self).consumer_flag().reader_head(),
            final(self).consumer_flag().writer_head() == old(self).consumer_flag().writer_head(),
            final(self).consumer_flag().id() == old(self).consumer_flag().id(),
            final(self).consumer_flag().checkout_id() == old(self).consumer_flag().checkout_id(),
            final(self).consumer_flag().enrollment_id() == old(self).consumer_flag().enrollment_id(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(reader) ==> {
                &&& final(self).consumer_flag().initial_reader_view() == Some(reader@.seen)
                &&& receipt@.unwrap().id() == final(self).consumer_flag().enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
                &&& receipt@.unwrap().parking_id() == parking_id
            },
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.consumer.0.prepare_free_reader(Ghost(head), Ghost(parking_id), Tracked(initial))
    }

    #[inline(always)]
    pub(super) fn prepare_free_writer(
        &mut self, Tracked(initial): Tracked<Option<ViewAt<WriterState>>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() == old(self).producer_flag().needs_initial_writer(),
            initial matches Some(writer) ==> {
                &&& writer.value().valid()
                &&& old(self).producer_flag().writer_head() == Some(writer.value().head())
                &&& writer.thread_view().contains(writer.value().required_view())
            },
            initial.is_none() ==> old(self).producer_flag().ready()
                && old(self).producer_flag().initial_reader_view().is_none()
                && old(self).producer_flag().initial_writer_start().is_none(),
        ensures
            final(self).consumer_flag() == old(self).consumer_flag(),
            final(self).producer_flag().ready(), !final(self).producer_flag().needs_initial_writer(),
            final(self).producer_flag().writer_head() == old(self).producer_flag().writer_head(),
            final(self).producer_flag().id() == old(self).producer_flag().id(),
            final(self).producer_flag().enrollment_id() == old(self).producer_flag().enrollment_id(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(writer) ==> {
                &&& final(self).producer_flag().initial_writer_start() matches Some((_, startup)) && startup == writer.thread_view()
                &&& final(self).producer_flag().initial_reader_view() == Some(writer.thread_view())
                &&& receipt@.unwrap().id() == final(self).producer_flag().enrollment_id()
                &&& receipt@.unwrap()@ == Some(writer.value().writer().id())
            },
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        self.producer.0.prepare_free_writer(Tracked(initial))
    }


    pub(super) closed spec fn producer_claim(&self) -> QueueClaim { self.producer.0 }

    pub(super) closed spec fn consumer_claim(&self) -> QueueClaim { self.consumer.0 }

    /// Takes both flags apart at exclusive cleanup and returns the roles each held, the producer's first.
    #[inline(always)]
    #[allow(dead_code, reason = "the bounded destructor composes this at the Core")]
    pub(super) fn withdraw_free_roles(
        &mut self, Tracked(producer): Tracked<Option<&ReaderEnrollment>>, Tracked(consumer): Tracked<Option<&ReaderEnrollment>>,
    ) -> (roles: (Tracked<FreeRoles>, Tracked<FreeRoles>))
        requires
            old(self).producer_flag().ready(), old(self).consumer_flag().ready(), old(self).producer_flag().writer_role(),
            producer matches Some(e) ==> e.id() == old(self).producer_flag().enrollment_id() && e@.is_some(),
            consumer matches Some(e) ==> e.id() == old(self).consumer_flag().enrollment_id() && e@.is_some(),
        ensures
            final(self).producer_flag().enrollment_id() == old(self).producer_flag().enrollment_id(),
            final(self).consumer_flag().enrollment_id() == old(self).consumer_flag().enrollment_id(),
            !final(self).producer_flag().ready(), !final(self).consumer_flag().ready(),
            roles.0@.holds_writer_role() == producer.is_some(),
            roles.1@.holds_reader_role() == consumer.is_some(),
            roles.0@.flag() == old(self).producer_flag().id(),
            roles.1@.flag() == old(self).consumer_flag().id(),
            producer matches Some(e) ==> !roles.0@.locked() ==> Some(roles.0@.writer_id()) == e@,
            consumer matches Some(e) ==> !roles.1@.locked() ==> {
                &&& Some(roles.1@.reader_id()) == e@
                &&& roles.1@.parking() == e.parking_id()
            },
            withdrawn(old(self).producer_claim(), final(self).producer_claim(), producer, roles.0@),
            withdrawn(old(self).consumer_claim(), final(self).consumer_claim(), consumer, roles.1@),
            final(self).producer_flag().reader_head() == old(self).producer_flag().reader_head(),
            final(self).producer_flag().writer_head() == old(self).producer_flag().writer_head(),
            final(self).consumer_flag().reader_head() == old(self).consumer_flag().reader_head(),
            final(self).consumer_flag().writer_head() == old(self).consumer_flag().writer_head(),
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let first = self.producer.0.withdraw_free_roles(Tracked(producer));
        let second = self.consumer.0.withdraw_free_roles(Tracked(consumer));
        (first, second)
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
            Tracked(receipt): Tracked<Option<&ReaderEnrollment>>, Tracked(shared): Tracked<Option<&Checkout>>,
            Tracked(exclusive): Tracked<&mut Option<Checkout>> -> acquired_role: (Tracked<Option<RoleRight>>, Ghost<(UpdateData, AtomicHistory<bool>)>, Tracked<Option<ReaderLease>>, Tracked<Option<WriterLease>>, Tracked<Option<FlagRefused>>)
        requires
            self.ready(), self.covers_startup(old(view)@),
            *old(exclusive) matches Some(pass) ==> self.reader_role() && pass.id() == self.checkout_id()
                && (pass@ matches Some((stamp, seen)) && old(view)@.contains(seen)),
            self.reader_role() && old(exclusive).is_none() ==> (shared matches Some(pass)
                && pass.id() == self.checkout_id() && pass@.is_none()),
            live matches Some(right) ==> right.matches(self),
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id(),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *old(exclusive) matches Some(pass) ==> {
                &&& acquired
                &&& acquired_role.0@.unwrap().stamp() == pass@.unwrap().0 + 1
                &&& final(exclusive).unwrap().id() == self.checkout_id()
                &&& final(exclusive).unwrap()@.is_none()
            },
            acquired == acquired_role.0@.is_some(),
            live.is_some() ==> !acquired,
            acquired ==> acquired_role.0@.unwrap().matches(self),
            acquired ==> acquired_role.0@.unwrap().checked_out(self, acquired_role.2@),
            acquired ==> acquired_role.0@.unwrap().resumed_writer(self, acquired_role.3@),
            acquired ==> acquired_role.0@.unwrap().reader_id() == ReaderLease::reader_id(acquired_role.2@),
            acquired ==> acquired_role.0@.unwrap().writer_id() == WriterLease::writer_id(acquired_role.3@),
            acquired && receipt.is_some() ==> if self.writer_role() {
                WriterLease::writer_id(acquired_role.3@) == receipt.unwrap()@
            } else {
                &&& ReaderLease::reader_id(acquired_role.2@) == receipt.unwrap()@
                &&& acquired_role.0@.unwrap().parking_id() == receipt.unwrap().parking_id()
            },
            (!self.writer_role() || !acquired) ==> acquired_role.3@.is_none(),
            acquired_role.3@ matches Some(writer) ==> {
                &&& writer.matches(self.id(), acquired_role.1@.0.load_timestamp + 1)
                &&& !writer.matches(self.id(), acquired_role.1@.0.load_timestamp)
                &&& self.writer_head() == Some(writer.progress().head())
                &&& final(view)@.contains(writer.progress().required_view())
                &&& (acquired_role.1@.0.load_message_view.contains(writer.progress().required_view())
                    || (self.initial_writer_start() matches Some((stamp, startup))
                        && stamp == acquired_role.1@.0.load_timestamp && startup.contains(writer.progress().required_view())))
            },
            acquired ==> acquired_role.0@.unwrap().stamp() == acquired_role.1@.0.load_timestamp + 1,
            acquired ==> final(view)@.contains(acquired_role.0@.unwrap().required_view()),
            acquired ==> final(view)@.contains(acquired_role.1@.0.load_message_view),
            (!self.reader_role() || !acquired) ==> acquired_role.2@.is_none(),
            acquired_role.2@ matches Some(reader) ==> {
                &&& reader.matches(self.id(), acquired_role.1@.0.load_timestamp + 1)
                &&& reader.stamp() == acquired_role.1@.0.load_timestamp + 1
                &&& !reader.matches(self.id(), acquired_role.1@.0.load_timestamp)
                &&& reader.ready_to_return()
                &&& reader.parking_id() == acquired_role.0@.unwrap().parking_id()
                &&& self.initial_reader_view().is_none() && reader.parking_id().is_some()
                    ==> reader.parking_receipt().is_some()
                &&& reader.parking_receipt() matches Some(receipt) ==> receipt.mark().is_some() ==> {
                    &&& receipt.matches_reader(reader.physical(), self.id())
                    &&& receipt.mark().unwrap().stamp < reader.stamp()
                    &&& acquired_role.1@.0.load_message_view.contains(reader.required_view())
                }
                &&& self.reader_head() == Some(reader.head())
                &&& final(view)@.contains(reader.required_view())
            },
            acquired_role.1@.0.success_order == Ordering::Acquire,
            acquired_role.1@.0.failure_order == Some(Ordering::Relaxed),
            acquired_role.1@.0.weak == Some(false),
            acquired_role.1@.1.get(acquired_role.1@.0.load_timestamp)
                == Some((!acquired, acquired_role.1@.0.load_message_view)),
            acquired ==> acquired_role.4@.is_none(),
            !acquired ==> (acquired_role.4@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()
                && refusal.attempted(old(view)@, final(view)@)
                && refusal.load() == acquired_role.1@.0 && refusal.history() == acquired_role.1@.1),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_take(&self) -> bool {
        self.0.roles_disjoint();
        proof_decl! {
            let tracked held = match live {
                Some(right) => Some(&right.claim),
                None => None,
            };
        }
        let (acquired, _claim, _receipt, _reader, _writer, _refusal, _read) = verus_exec_expr! {
            self.0.try_acquire(Tracked(view), Tracked(held), Tracked(receipt), Tracked(shared), Tracked(exclusive))
        };
        proof_decl! {
            let tracked right = if acquired {
                Some(RoleRight { read: _read.get(), cell: self.loc(), writer_role: self.writer_role(), claim: _claim.get().tracked_unwrap() })
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(right), _receipt, _reader, _writer, _refusal) }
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
            final(right).parking_id() == lease.parking_id(), registered@.parking_id() == lease.parking_id(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn enroll_reader(&self) {
        self.0.roles_disjoint();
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
        requires initial.is_some() ==> self.ready(), initial matches Some((right, lease)) ==> {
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
                &&& right.parking_id() == lease.parking_id() &&& receipt.parking_id() == lease.parking_id()
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn enroll_initial_held_reader(&self) {
        self.0.roles_disjoint();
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
                Some((RoleRight { read: None, cell: self.loc(), writer_role: false, claim }, lease, receipt))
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
        requires self.reader_role(), right.matches(self), receipt.id() == self.enrollment_id(),
        ensures right.reader_id() == receipt@, right.parking_id() == receipt.parking_id(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn authenticate_reader(&self) {
        self.0.roles_disjoint();
        verus_exec_expr! { self.0.authenticate_reader(Tracked(&right.claim), Tracked(receipt)) };
    }

    /// Authenticates the original writer against the held producer role.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "enrollment only moves erased writer authority"
    )]
    #[verus_spec(
        with Tracked(initial): Tracked<Option<(RoleRight, WriterLease)>>
            -> enrolled: Tracked<Option<(RoleRight, WriterLease, ReaderEnrollment)>>
        requires initial.is_some() ==> self.ready(), initial matches Some((right, lease)) ==> {
            &&& self.writer_role() &&& right.matches(self) &&& right.writer_id().is_none()
            &&& lease.matches(self.id(), right.stamp()) &&& self.writer_head() == Some(lease.progress().head())
        },
        ensures
            enrolled@.is_some() == initial.is_some(),
            initial matches Some((original, previous)) ==> enrolled@ matches Some((right, lease, receipt)) && {
                &&& right.matches(self) &&& right.stamp() == original.stamp()
                &&& right.required_view() == original.required_view() &&& lease == previous
                &&& right.writer_id() == Some(lease.progress().writer().id())
                &&& receipt.id() == self.enrollment_id() &&& receipt@ == Some(lease.progress().writer().id())
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn enroll_initial_held_writer(&self) {
        proof_decl! {
            let tracked request = if initial.is_some() {
                let tracked (right, lease) = initial.tracked_unwrap();
                Some((right.claim, lease))
            } else {
                None
            };
        }
        let _enrolled = verus_exec_expr! { self.0.enroll_initial_held_writer(Tracked(request)) };
        proof_decl! {
            let tracked enrollment = _enrolled.get();
            let tracked enrolled = if enrollment.is_some() {
                let tracked (claim, lease, receipt) = enrollment.tracked_unwrap();
                Some((RoleRight { read: None, cell: self.loc(), writer_role: true, claim }, lease, receipt))
            } else {
                None
            };
        }
        proof_with! { |= Tracked(enrolled) }
        ()
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the role witnesses to the return"
    )]
    #[verus_spec(
        with Tracked(right): Tracked<RoleRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(reader): Tracked<Option<ReaderLease>>, Tracked(writer): Tracked<Option<WriterLease>>,
            Tracked(exclusive): Tracked<&mut Option<Checkout>> -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            *old(exclusive) matches Some(pass) ==> self.reader_role() && pass.id() == self.checkout_id() && pass@.is_none(),
            right.matches(self), old(view)@.contains(right.required_view()),
            self.reader_role() ==> ReaderLease::reader_id(reader) == right.reader_id(),
            self.writer_role() ==> WriterLease::writer_id(writer) == right.writer_id(),
            writer matches Some(lease) ==> self.writer_role() && lease.matches(self.id(), right.stamp())
                && self.writer_head() == Some(lease.progress().head())
                && old(view)@.contains(lease.progress().required_view()),
            reader matches Some(lease) ==> self.reader_role() && lease.matches(self.id(), right.stamp())
                && lease.ready_to_return() && lease.parking_id() == right.parking_id() && self.reader_head() == Some(lease.head())
                && (self.initial_reader_view().is_none() && lease.parking_id().is_some() ==> lease.parking_receipt().is_some())
                && old(view)@.contains(lease.required_view()),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == self.checkout_id()
                && pass@ == Some((released.0@.timestamp, final(view)@)),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > right.stamp(),
            released.0@.message_view == final(view)@,
            released.1@.flag() == self.id(), released.1@.store() == released.0@,
            released.1@.history() == self.release_history(),
            writer matches Some(lease) ==> released.1@.writer_end() == Some(lease.progress().writer()@.end),
            writer.is_none() ==> released.1@.writer_end().is_none(),
            released.1@.parked() == ReaderLease::returned_mark(reader),
            released.1@.spsc_progress() == match reader {
                Some(lease) => {
                    let h = lease.physical()@.front_parked || ReaderLease::returned_mark(reader).is_some();
                    Some((lease.physical()@.published, h, h || lease.physical()@.republished))
                }
                None => None,
            },
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self) {
        self.0.roles_disjoint();
        let _released = verus_exec_expr! { self.0.release(Tracked(right.claim), Tracked(view), Tracked(reader), Tracked(writer), Tracked(exclusive)) };
        proof_with! { |= _released }
        ()
    }
}
