// verus: proven
//! Native queue claims and their exclusive role permissions.

#[cfg(verus_keep_ghost)]
use super::chunk::compact_payload::ParkingMark;
#[cfg(verus_keep_ghost)]
use super::consumer_reader::parked_reader_matches;
use super::consumer_reader::{
    EnrollmentValue, ParkedReader, PhysicalReader, ReaderEnrollment, ReaderLease,
};
use super::{WriterLease, WriterState};
mod receipt;
use super::{LatestRelease, ReleaseHistory, ReleaseObservation, ReleaseViews};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, PAtomicWeakBool, StoreData, UpdateData,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
pub use receipt::{FlagRefused, FlagReleased};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
#[cfg(verus_keep_ghost)]
use vstd::tokens::ValueToken;

pub(in crate::queues) mod teardown;

verus! {

broadcast use {euhedral_weak_memory::atomic_weak::group_view_history, euhedral_weak_memory::thread_view::group_thread_view_axioms};

pub open spec fn claim_namespace() -> int { 0 }

type Latest = (nat, bool, ThreadView, Option<Loc>, Option<Loc>, Option<int>);
pub(super) type Claim = GhostVar<Latest>;

/// Borrowing a claimed flag holds that consumer's place through a competing attempt.
pub type HeldClaim<'a> = Option<&'a Claim>;

/// Shared checkout borrows the Queue's token. An exclusive caller may carry
/// the free write in it from release through the next compare-exchange.
pub type Checkout = GhostVar<Option<(nat, ThreadView)>>;

/// The initial free write comes from construction. Every later free write
/// carries the receipt produced by releasing the previous consumer claim.
#[allow(dead_code, reason = "proof-only free write")]
tracked enum IdleWrite {
    Initial(ReleaseHistory, ReleaseObservation),
    Released(FlagReleased),
}

impl IdleWrite {
    spec fn records(self, history: InstanceId, stamp: nat) -> bool {
        match self {
            Self::Initial(log, entry) => {
                &&& log.id() == history
                &&& entry.instance_id() == history
                &&& entry.element().0 == stamp
                &&& entry.element().1@.1.is_some()
            }
            Self::Released(release) => {
                &&& release.history() == history
                &&& release.store().timestamp == stamp
                &&& release.spsc_progress().is_some()
            }
        }
    }

    spec fn position(self) -> int {
        match self {
            Self::Initial(_, entry) => entry.element().1@.1.unwrap().0,
            Self::Released(release) => release.spsc_progress().unwrap().0,
        }
    }

    proof fn agrees(tracked &self, tracked read: &ReleaseObservation)
        requires self.records(read.instance_id(), read.element().0),
        ensures read.element().1@.1.is_some(), read.element().1@.1.unwrap().0 == self.position(),
    {
        match self {
            Self::Initial(log, entry) => log.agrees(entry.element(), read.element(), entry, read),
            Self::Released(release) => release.agrees(read),
        }
    }
}

/// The exclusive claim token and the head at its last free write.
#[allow(dead_code, reason = "proof-only consumer checkout")]
pub tracked struct McIdle {
    tracked pass: Checkout,
    tracked view: ViewSeen,
    tracked write: IdleWrite,
}

impl McIdle {
    pub(in crate::queues) closed spec fn valid(&self, id: Loc, history: InstanceId) -> bool {
        &&& self.pass.id() == id
        &&& self.pass@ matches Some((stamp, seen))
        &&& seen == self.view@
        &&& self.write.records(history, stamp)
    }

    /// The exclusive permission already carries the view of its free write.
    pub closed spec fn seen(&self) -> ThreadView { self.view@ }

    pub proof fn borrow_view(tracked &self) -> (tracked seen: ViewSeen)
        ensures seen@ == self.seen(),
    { self.view }

    pub closed spec fn published(&self) -> int {
        self.write.position()
    }

    pub(in crate::queues) proof fn after_release(
        tracked pass: Checkout, tracked view: ViewSeen, tracked release: FlagReleased,
    ) -> (tracked idle: Self)
        requires
            pass@ == Some((release.store().timestamp, view@)),
            release.spsc_progress().is_some(),
        ensures
            idle.valid(pass.id(), release.history()),
            idle.seen() == view@,
            idle.published() == release.spsc_progress().unwrap().0,
    {
        Self { pass, view, write: IdleWrite::Released(release) }
    }
}

type McStart = (
    QueueClaim,
    Tracked<Option<Checkout>>,
    Tracked<Option<ReaderEnrollment>>,
    Tracked<Option<McIdle>>,
);

pub(in crate::queues) type McClaimAttempt = (
    bool,
    Tracked<Option<ConsumerRight>>,
    Tracked<Option<FlagRefused>>,
    Tracked<Option<Checkout>>,
);

type ClaimAttempt = (
    bool, Tracked<Option<Claim>>, Ghost<(UpdateData, AtomicHistory<bool>)>,
    Tracked<Option<ReaderLease>>, Tracked<Option<WriterLease>>, Tracked<Option<FlagRefused>>,
    Tracked<Option<ReleaseObservation>>,
);
type Enrollment = (GhostVarAuth<EnrollmentValue>, Option<GhostVar<EnrollmentValue>>);
type State = (
    (AtomicPointsTo<bool>, (ReleaseHistory, (LatestRelease, (ReleaseViews, GhostVarAuth<Option<(nat, ThreadView)>>)))),
    ((GhostVarAuth<Latest>, Option<Claim>), (Option<ParkedReader>, (Enrollment, Option<ViewAt<WriterState>>))),
);
type ClaimKey = (CellId, Loc, Option<CellId>, Loc, Option<(nat, ThreadView)>, Option<CellId>, InstanceId, Loc, bool);
type SharedClaim = ObjectiveInvariant<ClaimKey, State, ClaimPredicate>;

struct ClaimPredicate;

pub(super) open spec fn reader_release_entry(
    reader: Option<ParkedReader>,
) -> (Option<ParkingMark>, Option<(int, bool, bool)>) {
    match reader {
        Some(returned) => {
            let mark = if returned.1.1.is_some() {
                returned.1.1.unwrap().value().mark()
            } else {
                None
            };
            let held = returned.1.0@.front_parked || mark.is_some();
            let ready = held || returned.1.0@.republished;
            (mark, Some((returned.1.0@.published, held, ready)))
        }
        None => (None, None),
    }
}

impl InvariantPredicate<ClaimKey, State> for ClaimPredicate {
    closed spec fn inv(key: ClaimKey, state: State) -> bool {
        let ((points, (log, (tip, (views, checkout)))), ((authority, available), (reader, ((enrolled, pending), writer)))) = state;
        let (latest, locked, view, enrolled_id, parking_id, min_pub) = authority@;
        let history = points.hist();
        &&& checkout.id() == key.7
        &&& checkout@ matches Some((stamp, seen)) ==> key.2.is_some() && !locked && stamp == latest && seen == view
        &&& log.id() == key.6 && log.monotonic() == key.8
        &&& tip.instance_id() == key.6
        &&& views.instance_id() == key.6
        &&& forall |ts: nat| #[trigger] views.value().contains_key(ts) ==> {
            &&& history.get(ts) == Some((false, views.value()[ts]))
            &&& points.get_timestamp(views.value()[ts]) matches Some(t) && t >= ts
        }
        &&& tip.value().0 <= latest
        &&& !locked ==> {
            let entry = tip.value().1@;
            &&& tip.value().0 == latest
            &&& (entry.0, entry.1) == reader_release_entry(reader)
            &&& entry.2 matches Some(end) ==> (writer matches Some(parked) && parked.value().writer()@.end == end)
        }
        &&& min_pub == match tip.value().1@.1 {
            Some((p, _, _)) => Some(p),
            None => None,
        }
        &&& min_pub.is_some() ==> enrolled_id.is_some()
        &&& points.loc() == key.0
        &&& authority.id() == key.1
        &&& history.is_max_timestamp(latest)
        &&& history.get(latest) == Some((locked, view))
        &&& points.get_timestamp(view).is_some()
        &&& points.get_timestamp(view).unwrap() >= latest
        &&& closed_free_messages(history, latest)
        &&& locked == available.is_none()
        &&& available matches Some(token) ==> token.id() == key.1 && token@ == authority@
        &&& enrolled.id() == key.3 && enrolled@ == (enrolled_id, parking_id)
        &&& pending.is_some() == enrolled_id.is_none()
        &&& pending matches Some(token) ==> token.id() == key.3 && token@ == (None, None)
        &&& parking_id.is_some() ==> enrolled_id.is_some() && key.2.is_some()
        &&& key.2.is_some() ==> key.5.is_none()
        &&& key.2.is_none() && key.5.is_none() ==> enrolled_id.is_none()
        &&& reader.is_some() == (!locked && key.2.is_some() && enrolled_id.is_some())
        &&& writer.is_some() == (!locked && key.5.is_some() && enrolled_id.is_some())
        &&& writer matches Some(parked) ==> {
            &&& parked.value().valid()
            &&& key.5 == Some(parked.value().head())
            &&& enrolled_id == Some(parked.value().writer().id())
            &&& parked.thread_view().contains(parked.value().required_view())
            &&& (view.contains(parked.thread_view()) ||
                (key.4 matches Some((at, startup)) && at == latest && startup.contains(parked.thread_view())))
        }
        &&& reader matches Some(returned) ==> {
            &&& key.2 == Some(returned.0.0@)
            &&& enrolled_id == Some(returned.1.0.id())
            &&& parked_reader_matches(returned, key.1, parking_id)
            &&& parking_id.is_some() && key.4.is_none() ==> returned.0.1.is_some() || returned.1.1.is_some()
            &&& if returned.1.1.is_some() {
                let receipt = returned.1.1.unwrap();
                &&& Some(receipt.value().id()) == parking_id
                &&& receipt.value().mark().unwrap().stamp < latest
                &&& view.contains(receipt.thread_view())
            } else {
                view.contains(returned.1.0@.seen) ||
                    (key.4 matches Some((at, startup)) && at == latest && startup.contains(returned.1.0@.seen))
            }
        }
    }
}

pub open spec fn closed_free_messages(history: AtomicHistory<bool>, latest: nat) -> bool {
    forall|at: nat| #[trigger] history.get_value(at) == Some(false) && at != latest
        ==> history.contains_timestamp(at + 1)
}

pub(super) struct QueueClaim {
    native: PAtomicWeakBool,
    #[allow(dead_code, reason = "only the proof accesses the claim invariant")]
    invariant: Tracked<Option<SharedClaim>>,
    #[allow(dead_code, reason = "the unpublished constructor owns the initial flag state")]
    initial_free: Tracked<Option<State>>,
    #[allow(dead_code, reason = "the flag identity and startup view are erased")]
    key: Ghost<ClaimKey>,
}

pub(crate) type ConsumerRight = (Claim, ViewSeen, Option<ReaderLease>);

pub(super) closed spec fn belongs_to(right: ConsumerRight, id: Loc) -> bool {
    &&& right.0.id() == id && right.0@.1
    &&& right.1@.contains(right.0@.2)
    &&& ReaderLease::reader_id(right.2) == right.0@.3
    &&& right.2 matches Some(lease) ==> {
        &&& lease.matches(id, right.0@.0)
        &&& lease.ready_to_return()
        &&& right.0@.4.is_none()
        &&& (right.0@.5 matches Some(prev) ==> prev <= lease.physical()@.published)
        &&& lease.parking_id().is_none()
        &&& lease.parking_receipt().is_none()
        &&& right.1@.contains(lease.required_view())
    }
}

pub(in crate::queues) proof fn claim_identifies_reader(right: ConsumerRight, flag: Loc)
    requires belongs_to(right, flag),
    ensures right.0.id() == flag, right.0@.1,
{}

pub(in crate::queues) proof fn open_mc_reader(tracked right: ConsumerRight, id: Loc)
    -> (tracked out: (Claim, ViewSeen, PhysicalReader, Ghost<CellId>))
    requires
        belongs_to(right, id),
        right.2.is_some(),
    ensures
        out.0 == right.0,
        out.1 == right.1,
        out.2 == right.2.unwrap().physical(),
        out.3@ == right.2.unwrap().head(),
        out.0.id() == id && out.0@.1,
        out.0@.3 == Some(out.2.id()),
        out.0@.4.is_none(),
        out.0@.5 matches Some(prev) ==> prev <= out.2@.published,
        out.1@.contains(out.0@.2),
        !out.2@.parked,
        out.2@.at_published_head(),
        out.1@.contains(out.2@.seen),
{
    let tracked (claim, seen, lease_opt) = right;
    let tracked lease = lease_opt.tracked_unwrap();
    let ghost head = lease.head();
    let tracked physical = lease.into_plain_physical(id, claim@.0);
    (claim, seen, physical, Ghost(head))
}

pub(in crate::queues) proof fn close_mc_reader(
    tracked claim: Claim,
    tracked seen: ViewSeen,
    tracked physical: PhysicalReader,
    head: CellId,
    id: Loc,
) -> (tracked right: ConsumerRight)
    requires
        claim.id() == id && claim@.1,
        claim@.3 == Some(physical.id()),
        claim@.4.is_none(),
        claim@.5 matches Some(prev) ==> prev <= physical@.published,
        seen@.contains(claim@.2),
        !physical@.parked,
        physical@.at_published_head(),
        seen@.contains(physical@.seen),
    ensures
        belongs_to(right, id),
        right.0 == claim,
        right.1 == seen,
        right.2 matches Some(lease) && lease.physical() == physical && lease.head() == head,
{
    let tracked lease = ReaderLease::bind(head, id, claim@.0, None, physical);
    (claim, seen, Some(lease))
}

pub(crate) struct ConsumerLock<'a> {
    cell: &'a QueueClaim,
    #[allow(dead_code, reason = "only the proof accesses the release right")]
    right: Tracked<Option<ConsumerRight>>,
}

impl<'a> ConsumerLock<'a> {
    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        self.cell.wf() && self.cell.ready() && !self.cell.writer_role()
            && (self.right@ is Some ==> belongs_to(self.right@.unwrap(), self.cell.id()))
    }

    pub(super) closed spec fn active(&self) -> bool {
        self.right@ is Some
    }

    pub(super) closed spec fn id(&self) -> Loc {
        self.cell.id()
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.cell.namespace()
    }

    pub(super) closed spec fn checkout_id(&self) -> Loc { self.cell.checkout_id() }

    pub(super) closed spec fn reader_role(&self) -> bool { self.cell.reader_role() }

    pub(super) closed spec fn flag_cell(&self) -> CellId { self.cell.loc() }

    pub(super) closed spec fn release_history(&self) -> InstanceId { self.cell.release_history() }

    pub(super) closed spec fn monotonic_reader(&self) -> bool { self.cell.monotonic_reader() }

    pub(super) closed spec fn held_right(&self) -> Option<ConsumerRight> { self.right@ }

    #[inline(always)]
    pub(super) fn take_right(&mut self) -> (right: Tracked<ConsumerRight>)
        requires old(self).active(),
        ensures
            Some(right@) == old(self).held_right(),
            final(self).checkout_id() == old(self).checkout_id(),
            final(self).reader_role() == old(self).reader_role(),
            belongs_to(right@, old(self).id()), final(self).flag_cell() == old(self).flag_cell(),
            final(self).id() == old(self).id(),
            final(self).namespace() == old(self).namespace(),
            final(self).release_history() == old(self).release_history(),
            final(self).monotonic_reader() == old(self).monotonic_reader(),
            !final(self).active(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        Tracked(self.right.borrow_mut().tracked_take())
    }

    #[inline(always)]
    pub(super) fn put_right(&mut self, Tracked(right): Tracked<ConsumerRight>)
        requires !old(self).active(), belongs_to(right, old(self).id()),
        ensures
            final(self).active(),
            final(self).held_right() == Some(right),
            final(self).checkout_id() == old(self).checkout_id(),
            final(self).reader_role() == old(self).reader_role(),
            final(self).flag_cell() == old(self).flag_cell(),
            final(self).id() == old(self).id(),
            final(self).namespace() == old(self).namespace(),
            final(self).release_history() == old(self).release_history(),
            final(self).monotonic_reader() == old(self).monotonic_reader(),
        opens_invariants none
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            *self.right.borrow_mut() = Some(right);
        }
    }

    #[inline(always)]
    pub(super) fn release_with_view(
        &mut self,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    ) -> (released: Tracked<FlagReleased>)
        requires
            *old(exclusive) matches Some(pass) ==> old(self).reader_role()
                && pass.id() == old(self).checkout_id() && pass@.is_none(),
            old(self).active(),
            old(self).held_right() matches Some(right) && old(view)@ == right.1@,
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == old(self).checkout_id()
                && pass@ == Some((released@.store().timestamp, final(view)@)),
            !final(self).active(),
            final(view)@.contains(old(view)@),
            final(view)@ == released@.store().message_view,
            released@.flag() == old(self).id(), released@.cell() == old(self).flag_cell(),
            released@.history() == old(self).release_history(),
            released@.monotonic() == old(self).monotonic_reader(),
            old(self).held_right() matches Some(right) ==> {
                &&& released@.accounts_from(right.0@.5)
                &&& released@.store().message_view.contains(right.1@)
                &&& released@.spsc_progress() == match right.2 {
                    Some(lease) => Some((
                        lease.physical()@.published,
                        lease.physical()@.front_parked,
                        lease.physical()@.front_parked || lease.physical()@.republished,
                    )),
                    None => None,
                }
            },
            final(self).id() == old(self).id(),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let right = self.take_right();
        proof { use_type_invariant(&*self); }
        self.cell.release_right_with_view(right, Tracked(view), Tracked(exclusive))
    }

    #[inline(always)]
    pub(super) fn release(&mut self) -> (released: Tracked<FlagReleased>)
        requires old(self).active(),
        ensures
            !final(self).active(),
            released@.flag() == old(self).id(), released@.cell() == old(self).flag_cell(),
            released@.history() == old(self).release_history(),
            released@.monotonic() == old(self).monotonic_reader(),
            old(self).held_right() matches Some(right) ==> {
                &&& released@.accounts_from(right.0@.5)
                &&& released@.store().message_view.contains(right.1@)
                &&& released@.spsc_progress() == match right.2 {
                    Some(lease) => Some((
                        lease.physical()@.published,
                        lease.physical()@.front_parked,
                        lease.physical()@.front_parked || lease.physical()@.republished,
                    )),
                    None => None,
                }
            },
            final(self).id() == old(self).id(),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let right = self.take_right();
        proof { use_type_invariant(&*self); }
        self.cell.release_right(right)
    }
}

impl QueueClaim {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& self.key@.0 == self.native.loc()
        &&& self.reader_role() ==> !self.writer_role()
        &&& self.invariant@ matches Some(shared) ==> shared.constant() == self.key@
            && shared.namespace() == claim_namespace()
        &&& self.initial_free@ matches Some(state) ==> {
            &&& !self.ready()
            &&& !self.key@.8
            &&& (self.reader_role() || self.writer_role())
            &&& self.key@.4.is_none()
            &&& ClaimPredicate::inv(self.key@, state)
            &&& state.0.1.1.0.value().1@ == (None::<ParkingMark>, None::<(int, bool, bool)>, None::<int>)
            &&& !state.1.0.0@.1 && state.1.0.0@.3.is_none()
            &&& state.0.0.hist().is_singleton(state.1.0.0@.0, (false, state.1.0.0@.2))
        }
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.key@.0
    }

    pub closed spec fn id(&self) -> Loc {
        self.key@.1
    }

    pub closed spec fn namespace(&self) -> int {
        claim_namespace()
    }

    pub(super) closed spec fn checkout_id(&self) -> Loc { self.key@.7 }

    /// A borrowed exclusive checkout keeps the reader parked at the position
    /// authenticated by the latest free write.
    pub(super) proof fn agree_idle_reader(
        tracked &self, tracked idle: &McIdle, tracked receipt: &ReaderEnrollment,
        tracked reader_auth: &GhostVarAuth<super::consumer_reader::ReaderProgress>,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.ready(), self.initial_reader_view().is_none(),
            idle.valid(self.checkout_id(), self.release_history()),
            receipt.id() == self.enrollment_id(), receipt.parking_id().is_none(),
            receipt@ == Some(reader_auth.id()),
        ensures
            reader_auth@.at_published_head(),
            reader_auth@.published == idle.published(),
            idle.seen().contains(reader_auth@.seen),
        opens_invariants [claim_namespace()]
    {
        use_type_invariant(self);
        receipt.binding();
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().tracked_borrow().inner() => state => {
            let tracked history = &state.0.1;
            history.1.1.1.agree(&idle.pass);
            state.1.1.1.0.0.agree(&receipt.token);
            let tracked read = history.0.acquire(history.1.0.value(), &history.1.0);
            idle.write.agrees(&read);
            let tracked parked = state.1.1.0.tracked_borrow();
            reader_auth.agree(&parked.1.0);
        });
    }

    pub(super) proof fn share_consumption(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked idle: McIdle,
    ) -> (tracked shared: Shared<Checkout>)
        requires self.ready(), idle.valid(self.checkout_id(), self.release_history()),
        ensures shared@.id() == self.checkout_id(), shared@@.is_none(),
        opens_invariants [claim_namespace()]
    {
        use_type_invariant(self);
        let tracked mut pass = idle.pass;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().tracked_borrow().inner() => state => {
            state.0.1.1.1.1.update(&mut pass, None);
        });
        Shared::new(pass)
    }

    pub(super) closed spec fn release_history(&self) -> InstanceId { self.key@.6 }

    pub(super) closed spec fn monotonic_reader(&self) -> bool { self.key@.8 }

    pub(super) closed spec fn reader_head(&self) -> Option<CellId> { self.key@.2 }

    pub(super) open spec fn reader_role(&self) -> bool { self.reader_head().is_some() }

    pub(super) closed spec fn writer_head(&self) -> Option<CellId> { self.key@.5 }

    pub(super) open spec fn writer_role(&self) -> bool { self.writer_head().is_some() }

    #[inline(always)]
    pub(super) fn roles_disjoint(&self)
        ensures self.reader_role() ==> !self.writer_role(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
    }

    pub(super) closed spec fn enrollment_id(&self) -> Loc { self.key@.3 }

    pub(super) closed spec fn ready(&self) -> bool { self.invariant@.is_some() }

    pub(super) closed spec fn needs_initial_reader(&self) -> bool { self.initial_free@.is_some() && self.reader_role() }

    pub(super) closed spec fn needs_initial_writer(&self) -> bool { self.initial_free@.is_some() && self.writer_role() }

    pub(super) closed spec fn initial_reader_view(&self) -> Option<ThreadView> {
        if self.key@.4.is_some() { Some(self.key@.4.unwrap().1) } else { None }
    }

    pub(super) closed spec fn initial_writer_start(&self) -> Option<(nat, ThreadView)> {
        if self.writer_role() { self.key@.4 } else { None }
    }

    pub(super) closed spec fn initial_free_view(&self) -> Option<ThreadView> {
        match self.initial_free@ {
            Some(state) => Some(state.1.0.0@.2),
            None => None,
        }
    }

    pub(super) open spec fn covers_startup(&self, view: ThreadView) -> bool {
        self.initial_reader_view() matches Some(initial) ==> view.contains(initial)
    }

    #[allow(dead_code, reason = "used by single-role and proof queue constructors")]
    pub(super) fn new() -> (claim: Self)
        ensures claim.namespace() == claim_namespace(), !claim.reader_role(), !claim.writer_role(), claim.ready(), claim.initial_reader_view().is_none(), !claim.monotonic_reader(),
    {
        let (claim, _, _, _) = Self::initialize(false, Ghost(None), Ghost(None), Ghost(false));
        claim
    }

    #[inline(always)]
    pub(super) fn new_for_mc(
        Ghost(reader_head): Ghost<Option<CellId>>,
        Tracked(init_seen): Tracked<ViewSeen>,
        Tracked(initial_reader): Tracked<Option<PhysicalReader>>,
        Ghost(reserve): Ghost<bool>,
    ) -> ((claim, access, receipt, idle): McStart)
        requires
            reader_head.is_some() == initial_reader.is_some(),
            initial_reader matches Some(reader) ==> !reader@.parked && reader@.at_published_head()
                && init_seen@.contains(reader@.seen),
        ensures
            claim.namespace() == claim_namespace(),
            claim.reader_head() == reader_head,
            claim.writer_head().is_none(),
            claim.ready(),
            claim.monotonic_reader() == initial_reader.is_some(),
            claim.initial_reader_view().is_none(),
            access@.is_some() == (reader_head.is_some() && !reserve),
            idle@.is_some() == (reader_head.is_some() && reserve),
            idle@ matches Some(token) ==> token.valid(claim.checkout_id(), claim.release_history())
                && token.published() == initial_reader.unwrap()@.published,
            access@ matches Some(pass) ==> pass.id() == claim.checkout_id() && pass@.is_none(),
            receipt@.is_some() == initial_reader.is_some(),
            initial_reader matches Some(reader) ==> {
                &&& receipt@.unwrap().id() == claim.enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
                &&& receipt@.unwrap().parking_id().is_none()
            },
    {
        let (native, Tracked(points), Tracked(view), Ghost(at)) =
            PAtomicWeakBool::new_incl(false, Tracked(init_seen));
        let ghost enrolled_id = match &initial_reader {
            Some(reader) => Some(reader.id()),
            None => None,
        };
        let ghost init_pub = match &initial_reader {
            Some(reader) => Some(reader@.published),
            None => None,
        };
        let ghost latest = (at, false, view@, enrolled_id, None, init_pub);
        let tracked (authority, token) = GhostVarAuth::new(latest);
        let tracked (enrolled, enroll_token) = GhostVarAuth::new((enrolled_id, None));
        let ghost init_entry = match &initial_reader {
            Some(reader) => (
                None::<ParkingMark>,
                Some((
                    reader@.published,
                    reader@.front_parked,
                    reader@.front_parked || reader@.republished,
                )),
            ),
            None => (None::<ParkingMark>, None),
        };
        let ghost monotonic = initial_reader.is_some();
        let tracked (Tracked(log), Tracked(tip), _, Tracked(views), _, _) =
            ReleaseHistory::initialize_with(monotonic, at, Ghost((init_entry.0, init_entry.1, None::<int>)));
        let tracked (checkout, access_token) =
            GhostVarAuth::new(if reserve && initial_reader.is_some() { Some((at, view@)) } else { None });
        let ghost key = (
            native.loc(), authority.id(), reader_head, enrolled.id(),
            None, None, log.id(), checkout.id(), monotonic,
        );
        let tracked (parked, pending, access, receipt) = if initial_reader.is_some() {
            let tracked reader = initial_reader.tracked_unwrap();
            ThreadView::contains_trans(view@, init_seen@, reader@.seen);
            let tracked witness = ReaderEnrollment { token: enroll_token };
            witness.binding();
            (Some(((Ghost(reader_head.unwrap()), None), (reader, None))), None, Some(access_token), Some(witness))
        } else {
            (None, Some(enroll_token), None, None)
        };
        proof {
            assert(points.hist().get(at) == Some((false, view@)));
            assert(closed_free_messages(points.hist(), at));
        }
        let tracked (access, next) = if reserve && access.is_some() {
            (None, Some(McIdle {
                pass: access.tracked_unwrap(),
                view,
                write: IdleWrite::Initial(log.clone(), log.acquire(tip.value(), &tip)),
            }))
        } else {
            (access, None)
        };
        let tracked state = ((points, (log, (tip, (views, checkout)))), ((authority, Some(token)), (parked, ((enrolled, pending), None))));
        let tracked invariant = Some(SharedClaim::new(key, state, claim_namespace()));
        (
            Self { native, invariant: Tracked(invariant), initial_free: Tracked(None), key: Ghost(key) },
            Tracked(access),
            Tracked(receipt),
            Tracked(next),
        )
    }

    #[inline(always)]
    pub(super) fn initialize(
        held: bool, Ghost(reader_head): Ghost<Option<CellId>>, Ghost(writer_head): Ghost<Option<CellId>>,
        Ghost(defer_free): Ghost<bool>,
    )
        -> ((claim, initial, view, access): (Self, Tracked<Option<Claim>>, Tracked<ViewSeen>, Tracked<Checkout>))
        requires
            reader_head.is_some() ==> writer_head.is_none(),
            defer_free ==> !held && (reader_head.is_some() || writer_head.is_some()),
        ensures
            claim.namespace() == claim_namespace(), claim.reader_head() == reader_head, claim.writer_head() == writer_head,
            access@.id() == claim.checkout_id(), access@@.is_none(),
            claim.ready() == !defer_free,
            !claim.monotonic_reader(),
            claim.needs_initial_reader() == (defer_free && reader_head.is_some()),
            claim.needs_initial_writer() == (defer_free && writer_head.is_some()),
            claim.initial_reader_view().is_none(), claim.initial_writer_start().is_none(),
            held == initial@.is_some(),
            held ==> initial@.unwrap().id() == claim.id(),
            held ==> initial@.unwrap()@.1 && initial@.unwrap()@.3.is_none(),
            held ==> view@@.contains(initial@.unwrap()@.2),
    {
        let (native, Tracked(points), Tracked(view), Ghost(at)) = PAtomicWeakBool::new(held);
        let ghost latest = (at, held, view@, None, None, None);
        let tracked (authority, token) = GhostVarAuth::new(latest);
        let tracked (available, initial) = if held { (None, Some(token)) } else { (Some(token), None) };
        proof {
            assert(points.hist().get(at) == Some((held, view@)));
            assert(closed_free_messages(points.hist(), at));
        }
        let tracked (enrolled, pending) = GhostVarAuth::new((None, None));
        let tracked (Tracked(log), Tracked(tip), _, Tracked(views), _, _) = ReleaseHistory::initialize(at);
        let tracked (checkout, access) = GhostVarAuth::new(None);
        let ghost key = (native.loc(), authority.id(), reader_head, enrolled.id(), None, writer_head, log.id(), checkout.id(), false);
        let tracked state = ((points, (log, (tip, (views, checkout)))), ((authority, available), (None, ((enrolled, Some(pending)), None))));
        let tracked (invariant, initial_free) = if defer_free {
            (None, Some(state))
        } else {
            (Some(SharedClaim::new(key, state, claim_namespace())), None)
        };
        (Self { native, invariant: Tracked(invariant), initial_free: Tracked(initial_free), key: Ghost(key) },
            Tracked(initial), Tracked(view), Tracked(access))
    }

    #[inline(always)]
    pub(super) fn initialize_covered(
        held: bool, Ghost(reader_head): Ghost<Option<CellId>>, Ghost(writer_head): Ghost<Option<CellId>>,
        Ghost(defer_free): Ghost<bool>, Tracked(covering): Tracked<ViewSeen>,
    )
        -> ((claim, initial, view, access): (Self, Tracked<Option<Claim>>, Tracked<ViewSeen>, Tracked<Checkout>))
        requires
            reader_head.is_some() ==> writer_head.is_none(),
            defer_free ==> !held && (reader_head.is_some() || writer_head.is_some()),
        ensures
            claim.namespace() == claim_namespace(), claim.reader_head() == reader_head, claim.writer_head() == writer_head,
            access@.id() == claim.checkout_id(), access@@.is_none(),
            claim.ready() == !defer_free,
            !claim.monotonic_reader(),
            claim.needs_initial_reader() == (defer_free && reader_head.is_some()),
            claim.needs_initial_writer() == (defer_free && writer_head.is_some()),
            claim.initial_reader_view().is_none(), claim.initial_writer_start().is_none(),
            view@@.contains(covering@),
            defer_free ==> (claim.initial_free_view() matches Some(v) && v.contains(covering@)),
            held == initial@.is_some(),
            held ==> initial@.unwrap().id() == claim.id(),
            held ==> initial@.unwrap()@.1 && initial@.unwrap()@.3.is_none(),
            held ==> view@@.contains(initial@.unwrap()@.2),
    {
        let (native, Tracked(points), Tracked(view), Ghost(at)) = PAtomicWeakBool::new_incl(held, Tracked(covering));
        let ghost latest = (at, held, view@, None, None, None);
        let tracked (authority, token) = GhostVarAuth::new(latest);
        let tracked (available, initial) = if held { (None, Some(token)) } else { (Some(token), None) };
        proof {
            assert(points.hist().get(at) == Some((held, view@)));
            assert(closed_free_messages(points.hist(), at));
        }
        let tracked (enrolled, pending) = GhostVarAuth::new((None, None));
        let tracked (Tracked(log), Tracked(tip), _, Tracked(views), _, _) = ReleaseHistory::initialize(at);
        let tracked (claim_checkout, claim_access) = GhostVarAuth::new(None);
        let ghost key = (native.loc(), authority.id(), reader_head, enrolled.id(), None, writer_head, log.id(), claim_checkout.id(), false);
        let tracked state = ((points, (log, (tip, (views, claim_checkout)))), ((authority, available), (None, ((enrolled, Some(pending)), None))));
        let tracked (invariant, initial_free) = if defer_free {
            (None, Some(state))
        } else {
            (Some(SharedClaim::new(key, state, claim_namespace())), None)
        };
        (Self { native, invariant: Tracked(invariant), initial_free: Tracked(initial_free), key: Ghost(key) },
            Tracked(initial), Tracked(view), Tracked(claim_access))
    }

    /// Installs the reader in a deferred free flag whose initial write already covers the reader's view.
    #[inline(always)]
    pub(super) fn prepare_free_reader_covered(
        &mut self, Ghost(head): Ghost<CellId>, Tracked(initial): Tracked<Option<PhysicalReader>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() ==> old(self).needs_initial_reader(),
            !old(self).writer_role(),
            initial matches Some(reader) ==> old(self).reader_head() == Some(head)
                && !reader@.parked && reader@.at_published_head()
                && (old(self).initial_free_view() matches Some(v) && v.contains(reader@.seen)),
        ensures
            final(self).checkout_id() == old(self).checkout_id(),
            initial.is_some() ==> final(self).ready() && !final(self).needs_initial_reader()
                && final(self).initial_reader_view().is_none(),
            final(self).loc() == old(self).loc(), final(self).id() == old(self).id(),
            final(self).reader_head() == old(self).reader_head(),
            final(self).writer_head() == old(self).writer_head(),
            final(self).enrollment_id() == old(self).enrollment_id(),
            initial.is_some() ==> !final(self).monotonic_reader(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(reader) ==> {
                &&& receipt@.unwrap().id() == final(self).enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
                &&& receipt@.unwrap().parking_id().is_none()
            },
        opens_invariants none
        no_unwind
    {
        let tracked receipt;
        proof {
            use_type_invariant(&*self);
            if initial.is_some() {
                let tracked reader = initial.tracked_unwrap();
                let ghost prior_key = self.key@;
                let tracked ((points, (_old_log, (_old_tip, (_old_views, checkout)))), ((mut authority, available), (_, ((mut enrolled, pending), _)))) =
                    self.initial_free.borrow_mut().tracked_take();
                let ghost stamp = authority@.0;
                let ghost written = authority@.2;
                let tracked mut claim = available.tracked_unwrap();
                let tracked mut enrollment = pending.tracked_unwrap();
                let ghost id = Some(reader.id());
                let ghost init_entry = (
                    None::<ParkingMark>,
                    Some((reader@.published, reader@.front_parked, reader@.front_parked || reader@.republished)),
                );
                let tracked (Tracked(log), Tracked(tip), _, Tracked(views), _, _) =
                    ReleaseHistory::initialize_with(false, stamp, Ghost((init_entry.0, init_entry.1, None::<int>)));
                authority.update(&mut claim, (stamp, false, written, id, None, Some(reader@.published)));
                enrolled.update(&mut enrollment, (id, None));
                let ghost key = (prior_key.0, prior_key.1, prior_key.2, prior_key.3, None, prior_key.5, log.id(), prior_key.7, false);
                let tracked state = ((points, (log, (tip, (views, checkout)))), ((authority, Some(claim)), (Some(((Ghost(head), None), (reader, None))), ((enrolled, None), None))));
                self.key = Ghost(key);
                *self.invariant.borrow_mut() = Some(SharedClaim::new(key, state, claim_namespace()));
                let tracked witness = ReaderEnrollment { token: enrollment };
                witness.binding();
                receipt = Some(witness);
            } else {
                receipt = None;
            }
        }
        Tracked(receipt)
    }

    /// Installs the writer in a deferred free flag whose initial write already covers the writer's view.
    #[inline(always)]
    pub(super) fn prepare_free_writer_covered(
        &mut self, Tracked(initial): Tracked<Option<ViewAt<WriterState>>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() ==> old(self).needs_initial_writer(),
            initial matches Some(writer) ==> {
                &&& writer.value().valid()
                &&& old(self).writer_head() == Some(writer.value().head())
                &&& writer.thread_view().contains(writer.value().required_view())
                &&& (old(self).initial_free_view() matches Some(v) && v.contains(writer.thread_view()))
            },
        ensures
            initial.is_some() ==> final(self).ready() && !final(self).needs_initial_reader()
                && !final(self).needs_initial_writer()
                && final(self).initial_writer_start().is_none()
                && final(self).initial_reader_view().is_none(),
            final(self).loc() == old(self).loc(), final(self).id() == old(self).id(),
            final(self).reader_head() == old(self).reader_head(),
            final(self).writer_head() == old(self).writer_head(),
            final(self).enrollment_id() == old(self).enrollment_id(),
            initial.is_some() ==> !final(self).monotonic_reader(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(writer) ==> {
                &&& receipt@.unwrap().id() == final(self).enrollment_id()
                &&& receipt@.unwrap()@ == Some(writer.value().writer().id())
            },
        opens_invariants none
        no_unwind
    {
        let tracked receipt;
        proof {
            use_type_invariant(&*self);
            if initial.is_some() {
                let tracked writer = initial.tracked_unwrap();
                let ghost prior = self.key@;
                let tracked ((points, history), ((mut authority, available), (_, ((mut enrolled, pending), _)))) =
                    self.initial_free.borrow_mut().tracked_take();
                let ghost stamp = authority@.0;
                let ghost written = authority@.2;
                let tracked mut claim = available.tracked_unwrap();
                let tracked mut enrollment = pending.tracked_unwrap();
                let ghost id = Some(writer.value().writer().id());
                authority.update(&mut claim, (stamp, false, written, id, None, None));
                enrolled.update(&mut enrollment, (id, None));
                let ghost key = (prior.0, prior.1, prior.2, prior.3, None, prior.5, prior.6, prior.7, false);
                let tracked state = ((points, history), ((authority, Some(claim)), (None, ((enrolled, None), Some(writer)))));
                self.key = Ghost(key);
                *self.invariant.borrow_mut() = Some(SharedClaim::new(key, state, claim_namespace()));
                let tracked witness = ReaderEnrollment { token: enrollment };
                witness.binding();
                receipt = Some(witness);
            } else {
                receipt = None;
            }
        }
        Tracked(receipt)
    }

    /// Installs the reader in a deferred free flag without rewriting its native message.
    #[inline(always)]
    pub(super) fn prepare_free_reader(
        &mut self, Ghost(head): Ghost<CellId>, Ghost(parking_id): Ghost<Option<Loc>>, Tracked(initial): Tracked<Option<PhysicalReader>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() == old(self).needs_initial_reader(),
            !old(self).writer_role(),
            initial matches Some(reader) ==> old(self).reader_head() == Some(head)
                && !reader@.parked && reader@.at_published_head(),
            initial.is_none() ==> old(self).ready(),
        ensures
            final(self).checkout_id() == old(self).checkout_id(),
            final(self).ready(), !final(self).needs_initial_reader(),
            final(self).loc() == old(self).loc(), final(self).id() == old(self).id(),
            final(self).reader_head() == old(self).reader_head(),
            final(self).writer_head() == old(self).writer_head(),
            final(self).enrollment_id() == old(self).enrollment_id(),
            initial.is_some() ==> !final(self).monotonic_reader(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(reader) ==> {
                &&& final(self).initial_reader_view() == Some(reader@.seen)
                &&& receipt@.unwrap().id() == final(self).enrollment_id()
                &&& receipt@.unwrap()@ == Some(reader.id())
                &&& receipt@.unwrap().parking_id() == parking_id
            },
        opens_invariants none
        no_unwind
    {
        let tracked receipt;
        proof {
            use_type_invariant(&*self);
            if initial.is_some() {
                let tracked reader = initial.tracked_unwrap();
                let ghost prior_key = self.key@;
                let tracked ((points, (_old_log, (_old_tip, (_old_views, checkout)))), ((mut authority, available), (_, ((mut enrolled, pending), _)))) =
                    self.initial_free.borrow_mut().tracked_take();
                let ghost stamp = authority@.0;
                let ghost written = authority@.2;
                let tracked mut claim = available.tracked_unwrap();
                let tracked mut enrollment = pending.tracked_unwrap();
                let ghost id = Some(reader.id());
                let ghost init_entry = (
                    None::<ParkingMark>,
                    Some((reader@.published, reader@.front_parked, reader@.front_parked || reader@.republished)),
                );
                let tracked (Tracked(log), Tracked(tip), _, Tracked(views), _, _) =
                    ReleaseHistory::initialize_with(false, stamp, Ghost((init_entry.0, init_entry.1, None::<int>)));
                authority.update(&mut claim, (stamp, false, written, id, parking_id, Some(reader@.published)));
                enrolled.update(&mut enrollment, (id, parking_id));
                let ghost key = (prior_key.0, prior_key.1, prior_key.2, prior_key.3, Some((stamp, reader@.seen)), prior_key.5, log.id(), prior_key.7, false);
                let tracked state = ((points, (log, (tip, (views, checkout)))), ((authority, Some(claim)), (Some(((Ghost(head), None), (reader, None))), ((enrolled, None), None))));
                self.key = Ghost(key);
                *self.invariant.borrow_mut() = Some(SharedClaim::new(key, state, claim_namespace()));
                let tracked witness = ReaderEnrollment { token: enrollment };
                witness.binding();
                receipt = Some(witness);
            } else {
                receipt = None;
            }
        }
        Tracked(receipt)
    }

    /// Installs the writer without changing the initially free native flag.
    #[inline(always)]
    pub(super) fn prepare_free_writer(
        &mut self, Tracked(initial): Tracked<Option<ViewAt<WriterState>>>,
    ) -> (receipt: Tracked<Option<ReaderEnrollment>>)
        requires
            initial.is_some() == old(self).needs_initial_writer(),
            initial matches Some(writer) ==> {
                &&& writer.value().valid()
                &&& old(self).writer_head() == Some(writer.value().head())
                &&& writer.thread_view().contains(writer.value().required_view())
            },
            initial.is_none() ==> old(self).ready(),
        ensures
            final(self).ready(), !final(self).needs_initial_reader(), !final(self).needs_initial_writer(),
            final(self).loc() == old(self).loc(), final(self).id() == old(self).id(),
            final(self).reader_head() == old(self).reader_head(),
            final(self).writer_head() == old(self).writer_head(),
            final(self).enrollment_id() == old(self).enrollment_id(),
            initial.is_some() ==> !final(self).monotonic_reader(),
            initial.is_none() ==> *final(self) == *old(self),
            receipt@.is_some() == initial.is_some(),
            initial matches Some(writer) ==> {
                &&& final(self).initial_writer_start() matches Some((_, startup)) && startup == writer.thread_view()
                &&& final(self).initial_reader_view() == Some(writer.thread_view())
                &&& receipt@.unwrap().id() == final(self).enrollment_id()
                &&& receipt@.unwrap()@ == Some(writer.value().writer().id())
            },
        opens_invariants none
        no_unwind
    {
        let tracked receipt;
        proof {
            use_type_invariant(&*self);
            if initial.is_some() {
                let tracked writer = initial.tracked_unwrap();
                let ghost prior = self.key@;
                let tracked ((points, history), ((mut authority, available), (_, ((mut enrolled, pending), _)))) =
                    self.initial_free.borrow_mut().tracked_take();
                let ghost stamp = authority@.0;
                let ghost written = authority@.2;
                let tracked mut claim = available.tracked_unwrap();
                let tracked mut enrollment = pending.tracked_unwrap();
                let ghost id = Some(writer.value().writer().id());
                authority.update(&mut claim, (stamp, false, written, id, None, None));
                enrolled.update(&mut enrollment, (id, None));
                let ghost key = (prior.0, prior.1, prior.2, prior.3, Some((stamp, writer.thread_view())), prior.5, prior.6, prior.7, false);
                let tracked state = ((points, history), ((authority, Some(claim)), (None, ((enrolled, None), Some(writer)))));
                self.key = Ghost(key);
                *self.invariant.borrow_mut() = Some(SharedClaim::new(key, state, claim_namespace()));
                let tracked witness = ReaderEnrollment { token: enrollment };
                witness.binding();
                receipt = Some(witness);
            } else {
                receipt = None;
            }
        }
        Tracked(receipt)
    }

    #[inline(always)]
    #[allow(dead_code, reason = "exercised by Verus consumer claim proofs")]
    pub(super) fn try_take(&self)
        -> ((acquired, right, refused): (bool, Tracked<Option<ConsumerRight>>, Tracked<Option<FlagRefused>>))
        requires !self.reader_role(), !self.writer_role(), self.ready(), self.initial_reader_view().is_none(),
        ensures
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.id()) && right@.unwrap().2.is_none(),
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        self.try_take_with(Tracked(None), Tracked(None))
    }

    #[inline(always)]
    pub(super) fn try_take_with_at(
        &self,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(shared): Tracked<Option<&Checkout>>,
        Tracked(receipt): Tracked<Option<&ReaderEnrollment>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(prev_release): Tracked<Option<&FlagReleased>>,
        Tracked(peer): Tracked<HeldClaim<'_>>,
    )
        -> ((acquired, right, refused, exclusive): McClaimAttempt)
        requires
            peer matches Some(other) ==> other.id() == self.id() && other@.1,
            idle matches Some(token) ==> self.reader_role()
                && token.valid(self.checkout_id(), self.release_history()),
            !self.writer_role(), self.ready(), self.initial_reader_view().is_none(),
            self.reader_role() && idle.is_none() ==> (shared matches Some(pass)
                && pass.id() == self.checkout_id() && pass@.is_none()),
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id()
                && enrollment.parking_id().is_none(),
            self.reader_role() ==> receipt.is_some(),
            prev_release matches Some(rel) ==> {
                &&& rel.flag() == self.id()
                &&& rel.history() == self.release_history()
                &&& (self.monotonic_reader() ==> rel.monotonic())
                &&& old(view)@.contains(rel.store().message_view)
            },
        ensures
            peer.is_some() ==> !acquired,
            exclusive@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& acquired
                &&& exclusive@.unwrap().id() == self.checkout_id()
                &&& exclusive@.unwrap()@.is_none()
                &&& right@.unwrap().2 matches Some(lease)
                &&& lease.physical()@.published == token.published()
            },
            final(view)@.contains(old(view)@),
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.id()) && right@.unwrap().1@ == final(view)@,
            acquired ==> (right@.unwrap().2 matches Some(lease) ==>
                right@.unwrap().0@.5 == Some(lease.physical()@.published)),
            acquired && !self.reader_role() ==> right@.unwrap().2.is_none(),
            acquired && receipt.is_some() ==> {
                &&& right@.unwrap().0@.3 == receipt.unwrap()@
                &&& right@.unwrap().0@.4.is_none()
                &&& receipt.unwrap()@ matches Some(id) ==> (right@.unwrap().2 matches Some(lease)
                    && lease.physical().id() == id && self.reader_head() == Some(lease.head()))
            },
            acquired && self.monotonic_reader() ==> (
                prev_release matches Some(rel) ==> (
                    rel.spsc_progress() matches Some((prev_pub, _, _)) ==> (
                        right@.unwrap().2 matches Some(lease)
                            ==> prev_pub <= lease.physical()@.published
                    )
                )
            ),
            acquired == refused@.is_none(),
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()
                && refusal.attempted(old(view)@, final(view)@)),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost incoming = view@;
        let tracked (witness, mut pass) = if idle.is_some() {
            let tracked McIdle { pass, view: previous, write } = idle.tracked_unwrap();
            *view = view.join(previous);
            ThreadView::join_contains(incoming, previous@);
            (Some(write), Some(pass))
        } else {
            (None, None)
        };
        let ghost joined = view@;
        proof {
            ThreadView::contains_refl(incoming);
            if let Some(rel) = prev_release {
                ThreadView::contains_trans(joined, incoming, rel.store().message_view);
            }
        }
        let (acquired, Tracked(claim), _, Tracked(reader), Tracked(_writer), Tracked(refused), Tracked(read)) =
            self.try_acquire_inner(
                Tracked(&mut *view), Tracked(peer), Tracked(receipt), Tracked(shared),
                Tracked(&mut pass), Tracked(prev_release),
            );
        proof {
            ThreadView::contains_trans(view@, joined, incoming);
            if witness.is_some() {
                witness.tracked_borrow().agrees(read.tracked_borrow());
            }
            if let Some(lease) = &reader {
                assert(lease.parking_id().is_none());
                assert(lease.valid_for_flag(self.id()));
                assert(lease.parking_receipt().is_none());
            }
            if acquired && self.monotonic_reader() {
                if let Some(rel) = prev_release {
                    if rel.spsc_progress().is_some() {
                        if let Some(ref rd) = read {
                            if rd.element().1@.1.is_some() {
                                rel.order_before(rd);
                            }
                        }
                    }
                }
            }
        }
        let tracked right = if acquired {
            Some((claim.tracked_unwrap(), *view, reader))
        } else {
            None
        };
        (acquired, Tracked(right), Tracked(refused), Tracked(pass))
    }

    #[inline(always)]
    pub(super) fn try_take_with(
        &self,
        Tracked(shared): Tracked<Option<&Checkout>>,
        Tracked(receipt): Tracked<Option<&ReaderEnrollment>>,
    )
        -> ((acquired, right, refused): (bool, Tracked<Option<ConsumerRight>>, Tracked<Option<FlagRefused>>))
        requires
            !self.writer_role(), self.ready(), self.initial_reader_view().is_none(),
            self.reader_role() ==> (shared matches Some(pass)
                && pass.id() == self.checkout_id() && pass@.is_none()),
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id()
                && enrollment.parking_id().is_none(),
            self.reader_role() ==> receipt.is_some(),
        ensures
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.id()),
            acquired && !self.reader_role() ==> right@.unwrap().2.is_none(),
            acquired && receipt.is_some() ==> {
                &&& right@.unwrap().0@.3 == receipt.unwrap()@
                &&& right@.unwrap().0@.4.is_none()
                &&& receipt.unwrap()@ matches Some(id) ==> (right@.unwrap().2 matches Some(lease)
                    && lease.physical().id() == id && self.reader_head() == Some(lease.head()))
            },
            !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let (acquired, right, refused, _) = self.try_take_with_at(
            Tracked(&mut view), Tracked(shared), Tracked(receipt), Tracked(None), Tracked(None), Tracked(None),
        );
        (acquired, right, refused)
    }

    #[inline(always)]
    pub(super) fn lock_guard(&self) -> (guard: ConsumerLock<'_>)
        requires !self.writer_role(), self.ready(),
        ensures
            !guard.active(),
            guard.id() == self.id(),
            guard.flag_cell() == self.loc(),
            guard.namespace() == self.namespace(),
            guard.release_history() == self.release_history(),
            guard.monotonic_reader() == self.monotonic_reader(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        ConsumerLock { cell: self, right: Tracked(None) }
    }

    #[inline(always)]
    pub(super) fn release_right_with_view(
        &self,
        Tracked(right): Tracked<ConsumerRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    ) -> (released: Tracked<FlagReleased>)
        requires
            *old(exclusive) matches Some(pass) ==> self.reader_role()
                && pass.id() == self.checkout_id() && pass@.is_none(),
            belongs_to(right, self.id()),
            self.ready(),
            !self.writer_role(),
            old(view)@ == right.1@,
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == self.checkout_id()
                && pass@ == Some((released@.store().timestamp, final(view)@)),
            final(view)@.contains(old(view)@),
            final(view)@ == released@.store().message_view,
            released@.flag() == self.id(), released@.cell() == self.loc(),
            released@.history() == self.release_history(),
            released@.monotonic() == self.monotonic_reader(),
            released@.accounts_from(right.0@.5),
            released@.acquired() == right.0@.0,
            released@.store().timestamp > right.0@.0,
            released@.store().order == Ordering::Release,
            released@.store().message_view.contains(right.1@),
            released@.spsc_progress() == match right.2 {
                Some(lease) => Some((
                    lease.physical()@.published,
                    lease.physical()@.front_parked,
                    lease.physical()@.front_parked || lease.physical()@.republished,
                )),
                None => None,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked (claim, _seen, reader) = right;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            proof {
                state.1.0.0.agree(&claim);
                assert(claim@.3.is_some() ==> self.reader_role());
                assert(claim@.5.is_some() ==> claim@.3.is_some());
            }
        });
        assert(reader.is_some() ==> self.reader_role());
        let tracked reader = if reader.is_some() {
            Some(reader.tracked_unwrap().rebind_head(self.id(), claim@.0, self.reader_head().unwrap()))
        } else {
            None
        };
        let (_, released) = self.release(Tracked(claim), Tracked(view), Tracked(reader), Tracked(None), Tracked(exclusive));
        released
    }

    #[inline(always)]
    pub(super) fn release_right(&self, Tracked(right): Tracked<ConsumerRight>) -> (released: Tracked<FlagReleased>)
        requires belongs_to(right, self.id()), self.ready(), !self.writer_role(),
        ensures
            released@.flag() == self.id(), released@.cell() == self.loc(),
            released@.history() == self.release_history(),
            released@.monotonic() == self.monotonic_reader(),
            released@.accounts_from(right.0@.5),
            released@.acquired() == right.0@.0,
            released@.store().timestamp > right.0@.0,
            released@.store().order == Ordering::Release,
            released@.store().message_view.contains(right.1@),
            released@.spsc_progress() == match right.2 {
                Some(lease) => Some((
                    lease.physical()@.published,
                    lease.physical()@.front_parked,
                    lease.physical()@.front_parked || lease.physical()@.republished,
                )),
                None => None,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked (claim, mut view, reader) = right;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            proof {
                state.1.0.0.agree(&claim);
                assert(claim@.3.is_some() ==> self.reader_role());
                assert(claim@.5.is_some() ==> claim@.3.is_some());
            }
        });
        assert(reader.is_some() ==> self.reader_role());
        let tracked reader = if reader.is_some() {
            Some(reader.tracked_unwrap().rebind_head(self.id(), claim@.0, self.reader_head().unwrap()))
        } else {
            None
        };
        let tracked mut exclusive = None;
        let (_, released) = self.release(Tracked(claim), Tracked(&mut view), Tracked(reader), Tracked(None), Tracked(&mut exclusive));
        released
    }

    #[inline(always)]
    #[allow(clippy::redundant_pattern_matching, reason = "is_ok is not an atomic operation in Verus")]
    pub(super) fn try_acquire(
        &self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&Claim>>,
        Tracked(receipt): Tracked<Option<&ReaderEnrollment>>,
        Tracked(shared): Tracked<Option<&Checkout>>, Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    ) -> (out: ClaimAttempt)
        requires
            self.ready(), self.covers_startup(old(view)@),
            *old(exclusive) matches Some(pass) ==> self.reader_role() && pass.id() == self.checkout_id()
                && (pass@ matches Some((stamp, seen)) && old(view)@.contains(seen)),
            self.reader_role() && old(exclusive).is_none() ==> (shared matches Some(pass)
                && pass.id() == self.checkout_id() && pass@.is_none()),
            live matches Some(token) ==> token.id() == self.id() && token@.1,
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id(),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *old(exclusive) matches Some(pass) ==> {
                &&& out.0
                &&& out.1@.unwrap()@.0 == pass@.unwrap().0 + 1
                &&& final(exclusive).unwrap().id() == self.checkout_id()
                &&& final(exclusive).unwrap()@.is_none()
            },
            live.is_some() ==> !out.0,
            out.0 == out.1@.is_some(),
            out.0 ==> out.1@.unwrap().id() == self.id(),
            out.0 ==> out.1@.unwrap()@.0 == out.2@.0.load_timestamp + 1
                && out.1@.unwrap()@.1 && out.1@.unwrap()@.2 == out.2@.0.store_message_view,
            out.0 ==> out.1@.unwrap()@.3 ==
                if self.writer_role() { WriterLease::writer_id(out.4@) } else { ReaderLease::reader_id(out.3@) },
            out.0 && receipt.is_some() ==> out.1@.unwrap()@.3 == receipt.unwrap()@ && out.1@.unwrap()@.4 == receipt.unwrap().parking_id(),
            (!self.writer_role() || !out.0) ==> out.4@.is_none(),
            out.4@ matches Some(writer) ==> {
                &&& writer.matches(self.id(), out.2@.0.load_timestamp + 1)
                &&& self.writer_head() == Some(writer.progress().head())
                &&& final(view)@.contains(writer.progress().required_view())
                &&& !writer.matches(self.id(), out.2@.0.load_timestamp)
                &&& (out.2@.0.load_message_view.contains(writer.progress().required_view())
                    || (self.initial_writer_start() matches Some((stamp, startup))
                        && stamp == out.2@.0.load_timestamp && startup.contains(writer.progress().required_view())))
            },
            out.0 ==> final(view)@.contains(out.2@.0.store_message_view),
            out.0 ==> final(view)@.contains(out.2@.0.load_message_view),
            out.2@.0.success_order == Ordering::Acquire,
            out.2@.0.failure_order == Some(Ordering::Relaxed),
            out.2@.0.weak == Some(false),
            out.2@.1.get(out.2@.0.load_timestamp) == Some((!out.0, out.2@.0.load_message_view)),
            (!self.reader_role() || !out.0) ==> out.3@.is_none(),
            out.3@ matches Some(reader) ==> {
                &&& reader.matches(self.id(), out.2@.0.load_timestamp + 1)
                &&& reader.stamp() == out.2@.0.load_timestamp + 1
                &&& !reader.matches(self.id(), out.2@.0.load_timestamp)
                &&& reader.ready_to_return()
                &&& reader.parking_id() == out.1@.unwrap()@.4
                &&& out.1@.unwrap()@.5 == Some(reader.physical()@.published)
                &&& self.initial_reader_view().is_none() && reader.parking_id().is_some()
                    ==> reader.parking_receipt().is_some()
                &&& reader.parking_receipt() matches Some(receipt) ==> receipt.mark().is_some() ==> {
                    &&& receipt.matches_reader(reader.physical(), self.id())
                    &&& receipt.mark().unwrap().stamp < reader.stamp()
                    &&& out.2@.0.load_message_view.contains(reader.required_view())
                }
                &&& self.reader_head() == Some(reader.head())
                &&& final(view)@.contains(reader.required_view())
            },
            out.0 ==> (out.6@ matches Some(read) && {
                &&& read.instance_id() == self.release_history()
                &&& read.element().0 == out.2@.0.load_timestamp
                &&& read.element().1@.2 matches Some(end) ==> (out.4@ matches Some(lease)
                    && lease.progress().writer()@.end == end)
                &&& read.element().1@.0 matches Some(mark) ==> (out.3@ matches Some(lease)
                    && lease.parking_receipt() matches Some(kept) && kept.mark() == Some(mark))
                &&& read.element().1@.1 matches Some((ticket, held, ready)) ==> (out.3@ matches Some(lease) && {
                    let h = lease.physical()@.front_parked
                        || (lease.parking_receipt() matches Some(kept) && kept.mark().is_some());
                    &&& lease.physical()@.published == ticket
                    &&& h == held
                    &&& (h || lease.physical()@.republished) == ready
                })
            }),
            out.0 ==> out.5@.is_none(),
            !out.0 ==> (out.5@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()
                && refusal.attempted(old(view)@, final(view)@)
                && refusal.load() == out.2@.0 && refusal.history() == out.2@.1),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        self.try_acquire_inner(
            Tracked(view), Tracked(live), Tracked(receipt), Tracked(shared),
            Tracked(exclusive), Tracked(None),
        )
    }

    #[inline(always)]
    #[allow(clippy::redundant_pattern_matching, reason = "is_ok is not an atomic operation in Verus")]
    fn try_acquire_inner(
        &self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&Claim>>,
        Tracked(receipt): Tracked<Option<&ReaderEnrollment>>,
        Tracked(shared): Tracked<Option<&Checkout>>, Tracked(exclusive): Tracked<&mut Option<Checkout>>,
        Tracked(prev_release): Tracked<Option<&FlagReleased>>,
    ) -> (out: ClaimAttempt)
        requires
            self.ready(), self.covers_startup(old(view)@),
            *old(exclusive) matches Some(pass) ==> self.reader_role() && pass.id() == self.checkout_id()
                && (pass@ matches Some((stamp, seen)) && old(view)@.contains(seen)),
            self.reader_role() && old(exclusive).is_none() ==> (shared matches Some(pass)
                && pass.id() == self.checkout_id() && pass@.is_none()),
            live matches Some(token) ==> token.id() == self.id() && token@.1,
            receipt matches Some(enrollment) ==> enrollment.id() == self.enrollment_id(),
            prev_release matches Some(rel) ==> {
                &&& rel.flag() == self.id()
                &&& rel.history() == self.release_history()
                &&& (self.monotonic_reader() ==> rel.monotonic())
                &&& old(view)@.contains(rel.store().message_view)
            },
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *old(exclusive) matches Some(pass) ==> {
                &&& out.0
                &&& out.1@.unwrap()@.0 == pass@.unwrap().0 + 1
                &&& final(exclusive).unwrap().id() == self.checkout_id()
                &&& final(exclusive).unwrap()@.is_none()
            },
            prev_release matches Some(rel) ==> rel.store().timestamp <= out.2@.0.load_timestamp,
            live.is_some() ==> !out.0,
            out.0 == out.1@.is_some(),
            out.0 ==> out.1@.unwrap().id() == self.id(),
            out.0 ==> out.1@.unwrap()@.0 == out.2@.0.load_timestamp + 1
                && out.1@.unwrap()@.1 && out.1@.unwrap()@.2 == out.2@.0.store_message_view,
            out.0 ==> out.1@.unwrap()@.3 ==
                if self.writer_role() { WriterLease::writer_id(out.4@) } else { ReaderLease::reader_id(out.3@) },
            out.0 && receipt.is_some() ==> out.1@.unwrap()@.3 == receipt.unwrap()@ && out.1@.unwrap()@.4 == receipt.unwrap().parking_id(),
            (!self.writer_role() || !out.0) ==> out.4@.is_none(),
            out.4@ matches Some(writer) ==> {
                &&& writer.matches(self.id(), out.2@.0.load_timestamp + 1)
                &&& self.writer_head() == Some(writer.progress().head())
                &&& final(view)@.contains(writer.progress().required_view())
                &&& !writer.matches(self.id(), out.2@.0.load_timestamp)
                &&& (out.2@.0.load_message_view.contains(writer.progress().required_view())
                    || (self.initial_writer_start() matches Some((stamp, startup))
                        && stamp == out.2@.0.load_timestamp && startup.contains(writer.progress().required_view())))
            },
            out.0 ==> final(view)@.contains(out.2@.0.store_message_view),
            out.0 ==> final(view)@.contains(out.2@.0.load_message_view),
            out.2@.0.success_order == Ordering::Acquire,
            out.2@.0.failure_order == Some(Ordering::Relaxed),
            out.2@.0.weak == Some(false),
            out.2@.1.get(out.2@.0.load_timestamp) == Some((!out.0, out.2@.0.load_message_view)),
            (!self.reader_role() || !out.0) ==> out.3@.is_none(),
            out.3@ matches Some(reader) ==> {
                &&& reader.matches(self.id(), out.2@.0.load_timestamp + 1)
                &&& reader.stamp() == out.2@.0.load_timestamp + 1
                &&& !reader.matches(self.id(), out.2@.0.load_timestamp)
                &&& reader.ready_to_return()
                &&& reader.parking_id() == out.1@.unwrap()@.4
                &&& out.1@.unwrap()@.5 == Some(reader.physical()@.published)
                &&& self.initial_reader_view().is_none() && reader.parking_id().is_some()
                    ==> reader.parking_receipt().is_some()
                &&& reader.parking_receipt() matches Some(receipt) ==> receipt.mark().is_some() ==> {
                    &&& receipt.matches_reader(reader.physical(), self.id())
                    &&& receipt.mark().unwrap().stamp < reader.stamp()
                    &&& out.2@.0.load_message_view.contains(reader.required_view())
                }
                &&& self.reader_head() == Some(reader.head())
                &&& final(view)@.contains(reader.required_view())
            },
            out.0 ==> (out.6@ matches Some(read) && {
                &&& read.instance_id() == self.release_history()
                &&& read.element().0 == out.2@.0.load_timestamp
                &&& (out.3@.is_some() ==> read.element().1@.1.is_some())
                &&& read.element().1@.2 matches Some(end) ==> (out.4@ matches Some(lease)
                    && lease.progress().writer()@.end == end)
                &&& read.element().1@.0 matches Some(mark) ==> (out.3@ matches Some(lease)
                    && lease.parking_receipt() matches Some(kept) && kept.mark() == Some(mark))
                &&& read.element().1@.1 matches Some((ticket, held, ready)) ==> (out.3@ matches Some(lease) && {
                    let h = lease.physical()@.front_parked
                        || (lease.parking_receipt() matches Some(kept) && kept.mark().is_some());
                    &&& lease.physical()@.published == ticket
                    &&& h == held
                    &&& (h || lease.physical()@.republished) == ready
                })
            }),
            out.0 ==> out.5@.is_none(),
            !out.0 ==> (out.5@ matches Some(refusal) && refusal.flag() == self.id() && refusal.cell() == self.loc()
                && refusal.attempted(old(view)@, final(view)@)
                && refusal.load() == out.2@.0 && refusal.history() == out.2@.1),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let acquired: bool;
        let ghost observation;
        let tracked mut claim = None;
        let tracked mut acquired_reader = None;
        let tracked mut acquired_writer = None;
        let tracked mut refusal = None;
        let tracked mut read = None;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            let tracked ((mut points, (log, (tip, (views, mut checkout)))), ((mut authority, mut available), (mut reader, (enrollment, mut writer)))) = state;
            let ghost before = points.hist();
            let ghost latest = authority@.0;
            let ghost points_before = points;
            let ghost view_before = view@;
            proof {
                if let Some(rel) = prev_release {
                    let tracked vt = rel.borrow_view_tok();
                    log.has_view((rel.store().timestamp, rel.store().message_view), &views, vt);
                    points.get_timestamp_monotonic(view_before, rel.store().message_view);
                }
                if exclusive.is_some() {
                    checkout.agree(exclusive.tracked_borrow());
                    assert(!authority@.1);
                    points.get_timestamp_monotonic(view@, authority@.2);
                } else if self.reader_role() {
                    checkout.agree(shared.tracked_unwrap());
                }
            }
            let (result, Ghost(update)) = self.native.compare_exchange(
                false, true, Ordering::Acquire, Ordering::Relaxed,
                Tracked(view), Tracked(&mut points),
            );
            acquired = matches!(result, Ok(_));
            proof {
                observation = (update, before);
                if acquired {
                    if receipt.is_some() {
                        let tracked known = receipt.tracked_unwrap();
                        known.binding();
                        enrollment.0.agree(&known.token);
                    }
                    if let Some(live) = live {
                        authority.agree(live);
                        assert(authority@.1);
                    }
                    assert(before.get_value(update.load_timestamp) == Some(false));
                    assert(!before.contains_timestamp(update.load_timestamp + 1));
                    assert(closed_free_messages(before, latest));
                    assert(update.load_timestamp == latest);
                    assert(authority@.1 == false);
                    if exclusive.is_some() {
                        checkout.update(exclusive.tracked_borrow_mut(), None);
                    }
                    read = Some(log.acquire(tip.value(), &tip));
                    let tracked mut token = available.tracked_unwrap();
                    let ghost written = (latest + 1, true, update.store_message_view, authority@.3, authority@.4, authority@.5);
                    authority.update(&mut token, written);
                    assert forall|ts: nat| #[trigger] points.hist().contains_timestamp(ts) implies ts <= latest + 1 by {
                        if ts != latest + 1 {
                            assert(before.contains_timestamp(ts));
                        }
                    }
                    assert forall|at: nat| #[trigger] points.hist().get_value(at) == Some(false)
                        && at != latest + 1 implies points.hist().contains_timestamp(at + 1) by {
                        assert(at != latest + 1);
                        assert(before.get_value(at) == Some(false));
                        if at != latest {
                            assert(before.contains_timestamp(at + 1));
                        }
                    }
                    assert(view@.contains(update.load_message_view));
                    available = None;
                    claim = Some(token);
                    if reader.is_some() {
                        let tracked returned = reader.tracked_unwrap();
                        if returned.1.1.is_some() {
                            let ghost receipt = returned.1.1.unwrap();
                            ThreadView::contains_trans(view@, update.load_message_view, receipt.thread_view());
                            ThreadView::contains_trans(update.load_message_view, receipt.thread_view(), returned.1.0@.seen);
                            ThreadView::contains_trans(view@, receipt.thread_view(), returned.1.0@.seen);
                        } else if !update.load_message_view.contains(returned.1.0@.seen) {
                            let ghost startup = self.key@.4.unwrap().1;
                            ThreadView::contains_trans(view@, old(view)@, startup);
                            ThreadView::contains_trans(view@, startup, returned.1.0@.seen);
                        }
                        assert(view@.contains(returned.1.0@.seen));
                        let tracked lease = ReaderLease::from_flag(self.id(), latest + 1, authority@.4, returned, *view);
                        lease.is_stale(self.id(), latest);
                        acquired_reader = Some(lease);
                        reader = None;
                    }
                    if writer.is_some() {
                        let tracked parked = writer.tracked_unwrap();
                        if !update.load_message_view.contains(parked.thread_view()) {
                            let ghost startup = self.key@.4.unwrap().1;
                            ThreadView::contains_trans(view@, old(view)@, startup);
                            ThreadView::contains_trans(view@, startup, parked.thread_view());
                        }
                        ThreadView::contains_trans(view@, parked.thread_view(), parked.value().required_view());
                        if update.load_message_view.contains(parked.thread_view()) {
                            ThreadView::contains_trans(update.load_message_view, parked.thread_view(), parked.value().required_view());
                        } else {
                            let ghost startup = self.key@.4.unwrap().1;
                            ThreadView::contains_trans(startup, parked.thread_view(), parked.value().required_view());
                        }
                        let tracked lease = WriterLease::resume(self.id(), latest + 1, parked, *view);
                        assert(!lease.matches(self.id(), latest));
                        acquired_writer = Some(lease);
                        writer = None;
                    }
                } else {
                    assert(result == Err(true));
                    assert(before.get(update.load_timestamp) == Some((true, update.load_message_view)));
                    // A free release covered by the incoming view can lose only to a later holder.
                    assert forall |ts: nat| #[trigger] views.value().contains_key(ts)
                        && view_before.contains(views.value()[ts]) implies ts < update.load_timestamp by {
                        points_before.get_timestamp_monotonic(view_before, views.value()[ts]);
                        assert(ts <= update.load_timestamp);
                        assert(before.get(ts) == Some((false, views.value()[ts])));
                    };
                    if exclusive.is_some() {
                        assert(update.load_timestamp >= latest);
                        assert(update.load_timestamp == latest);
                        assert(before.get_value(latest) == Some(true));
                    }
                    refusal = Some(FlagRefused::mint(&authority, points_before, points, view_before, view@, update));
                }
                state = ((points, (log, (tip, (views, checkout)))), ((authority, available), (reader, (enrollment, writer))));
            }
        });
        (acquired, Tracked(claim), Ghost(observation), Tracked(acquired_reader), Tracked(acquired_writer), Tracked(refusal), Tracked(read))
    }

    proof fn enroll_held(
        &self, tracked state: State, tracked token: &mut Claim, lease: &ReaderLease,
    ) -> (tracked out: (State, ReaderEnrollment))
        requires
            ClaimPredicate::inv(self.key@, state),
            self.reader_role(), old(token).id() == self.id(), old(token)@.1, old(token)@.3.is_none(),
            lease.matches(self.id(), old(token)@.0), lease.at_published_head(), self.reader_head() == Some(lease.head()),
        ensures
            ClaimPredicate::inv(self.key@, out.0),
            final(token).id() == old(token).id(),
            final(token)@ == (old(token)@.0, true, old(token)@.2, Some(lease.physical().id()), lease.parking_id(), old(token)@.5),
            out.1.id() == self.enrollment_id(), out.1@ == Some(lease.physical().id()), out.1.parking_id() == lease.parking_id(),
    {
        let tracked ((points, history), ((mut authority, available), (reader, ((mut enrolled, pending), writer)))) = state;
        authority.agree(token);
        assert(reader.is_none() && available.is_none());
        let tracked mut initialized = pending.tracked_unwrap();
        let ghost (stamp, held, seen, _, _, min_pub) = authority@;
        let ghost reader_id = lease.physical().id();
        authority.update(token, (stamp, held, seen, Some(reader_id), lease.parking_id(), min_pub));
        enrolled.update(&mut initialized, (Some(reader_id), lease.parking_id()));
        let tracked witness = ReaderEnrollment { token: initialized };
        witness.binding();
        (((points, history), ((authority, available), (reader, ((enrolled, None), writer)))), witness)
    }

    /// Enrolls the initialized reader in an already-held consumer role.
    #[inline(always)]
    #[allow(dead_code, reason = "the typed constructor supplies the physical reader")]
    pub(super) fn enroll_reader(
        &self, Tracked(token): Tracked<&mut Claim>, Tracked(lease): Tracked<&ReaderLease>,
    ) -> (receipt: Tracked<ReaderEnrollment>)
        requires
            self.ready(), self.reader_role(), old(token).id() == self.id(), old(token)@.1, old(token)@.3.is_none(),
            lease.matches(self.id(), old(token)@.0), lease.at_published_head(), self.reader_head() == Some(lease.head()),
        ensures
            final(token).id() == old(token).id(),
            final(token)@ == (old(token)@.0, true, old(token)@.2, Some(lease.physical().id()), lease.parking_id(), old(token)@.5),
            receipt@.id() == self.enrollment_id(), receipt@@ == Some(lease.physical().id()), receipt@.parking_id() == lease.parking_id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked receipt;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            proof {
                let tracked (next, enrolled) = self.enroll_held(state, token, lease);
                state = next;
                receipt = enrolled;
            }
        });
        Tracked(receipt)
    }

    /// Enrolls the initial held reader when the constructor has single roles.
    #[inline(always)]
    pub(super) fn enroll_initial_held_reader(
        &self, Tracked(initial): Tracked<Option<(Claim, ReaderLease)>>,
    ) -> (out: Tracked<Option<(Claim, ReaderLease, ReaderEnrollment)>>)
        requires initial.is_some() ==> self.ready(), initial matches Some((token, lease)) ==> {
            &&& self.reader_role() &&& token.id() == self.id() &&& token@.1 &&& token@.3.is_none()
            &&& lease.matches(self.id(), token@.0) &&& lease.at_published_head() &&& self.reader_head() == Some(lease.head())
        },
        ensures
            out@.is_some() == initial.is_some(),
            initial matches Some((original, previous)) ==> out@ matches Some((token, lease, receipt)) && {
                &&& token.id() == original.id() &&& lease == previous
                &&& token@ == (original@.0, true, original@.2, Some(lease.physical().id()), lease.parking_id(), original@.5)
                &&& receipt.id() == self.enrollment_id() &&& receipt@ == Some(lease.physical().id()) &&& receipt.parking_id() == lease.parking_id()
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked credit = create_open_invariant_credit();
        let tracked mut enrolled: Option<(Claim, ReaderLease, ReaderEnrollment)> = None;
        proof {
            use_type_invariant(self);
            if initial.is_some() {
                open_atomic_invariant_in_proof!(credit => self.invariant.borrow().tracked_borrow().inner() => state => {
                    let tracked (mut token, lease) = initial.tracked_unwrap();
                    let tracked (next, receipt) = self.enroll_held(state, &mut token, &lease);
                    state = next;
                    enrolled = Some((token, lease, receipt));
                });
            }
        }
        Tracked(enrolled)
    }

    /// Enrolls the original writer before the held producer can release it.
    #[inline(always)]
    pub(super) fn enroll_initial_held_writer(
        &self, Tracked(initial): Tracked<Option<(Claim, WriterLease)>>,
    ) -> (out: Tracked<Option<(Claim, WriterLease, ReaderEnrollment)>>)
        requires
            initial.is_some() ==> self.ready(), initial matches Some((token, lease)) ==> {
                &&& self.writer_role() &&& token.id() == self.id() &&& token@.1 &&& token@.3.is_none()
                &&& lease.matches(self.id(), token@.0) &&& self.writer_head() == Some(lease.progress().head())
            },
        ensures
            out@.is_some() == initial.is_some(),
            initial matches Some((original, previous)) ==> out@ matches Some((token, lease, receipt)) && {
                &&& token.id() == original.id() &&& lease == previous
                &&& token@ == (original@.0, true, original@.2, Some(lease.progress().writer().id()), None, original@.5)
                &&& receipt.id() == self.enrollment_id() &&& receipt@ == Some(lease.progress().writer().id())
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked credit = create_open_invariant_credit();
        let tracked mut enrolled: Option<(Claim, WriterLease, ReaderEnrollment)> = None;
        proof {
            use_type_invariant(self);
            if initial.is_some() {
                open_atomic_invariant_in_proof!(credit => self.invariant.borrow().tracked_borrow().inner() => state => {
                    let tracked (mut token, lease) = initial.tracked_unwrap();
                    let tracked ((points, history), ((mut authority, available), (reader, ((mut enrollment, pending), writer)))) = state;
                    authority.agree(&token);
                    let tracked mut receipt = pending.tracked_unwrap();
                    let ghost (stamp, held, seen, _, _, min_pub) = authority@;
                    let ghost id = Some(lease.progress().writer().id());
                    authority.update(&mut token, (stamp, held, seen, id, None, min_pub));
                    enrollment.update(&mut receipt, (id, None));
                    state = ((points, history), ((authority, available), (reader, ((enrollment, None), writer))));
                    let tracked witness = ReaderEnrollment { token: receipt };
                    witness.binding();
                    enrolled = Some((token, lease, witness));
                });
            }
        }
        Tracked(enrolled)
    }

    #[inline(always)]
    #[allow(dead_code, reason = "checked consumer issuance clients authenticate the enrollment")]
    pub(super) fn authenticate_reader(
        &self, Tracked(token): Tracked<&Claim>, Tracked(receipt): Tracked<&ReaderEnrollment>,
    )
        requires self.ready(), token.id() == self.id(), token@.1, receipt.id() == self.enrollment_id(),
        ensures token@.3 == receipt@, token@.4 == receipt.parking_id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            proof {
                state.1.0.0.agree(token);
                receipt.binding();
                state.1.1.1.0.0.agree(&receipt.token);
            }
        });
    }

    #[inline(always)]
    pub(super) fn release(
        &self, Tracked(token): Tracked<Claim>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(reader): Tracked<Option<ReaderLease>>, Tracked(writer): Tracked<Option<WriterLease>>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>,
    )
        -> (released: (Ghost<StoreData>, Tracked<FlagReleased>))
        requires
            *old(exclusive) matches Some(pass) ==> self.reader_role() && pass.id() == self.checkout_id() && pass@.is_none(),
            self.ready(), token.id() == self.id(), token@.1, old(view)@.contains(token@.2),
            self.reader_role() ==> ReaderLease::reader_id(reader) == token@.3,
            self.writer_role() ==> WriterLease::writer_id(writer) == token@.3,
            self.monotonic_reader() && token@.5.is_some() ==> reader.is_some(),
            self.monotonic_reader() ==> (
                reader matches Some(lease) ==> (
                    token@.5 matches Some(prev) ==> prev <= lease.physical()@.published
                )
            ),
            writer matches Some(lease) ==> self.writer_role() && lease.matches(self.id(), token@.0)
                && self.writer_head() == Some(lease.progress().head())
                && old(view)@.contains(lease.progress().required_view()),
            reader matches Some(lease) ==> self.reader_role() && lease.matches(self.id(), token@.0)
                && lease.ready_to_return() && lease.parking_id() == token@.4 && self.reader_head() == Some(lease.head())
                && (self.initial_reader_view().is_none() && lease.parking_id().is_some() ==> lease.parking_receipt().is_some())
                && old(view)@.contains(lease.required_view()),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> pass.id() == self.checkout_id()
                && pass@ == Some((released.0@.timestamp, final(view)@)),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > token@.0,
            final(view)@ == released.0@.message_view,
            released.1@.flag() == self.id(), released.1@.cell() == self.loc(), released.1@.role() == token@.3,
            released.1@.acquired() == token@.0,
            released.1@.store() == released.0@, released.1@.history() == self.release_history(),
            released.1@.monotonic() == self.monotonic_reader(),
            released.1@.accounts_from(token@.5),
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
    {
        proof { use_type_invariant(self); }
        let ghost released;
        let tracked receipt;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            let tracked ((mut points, (log, (mut tip, (mut views, mut checkout)))), ((mut authority, _available), (_previous_reader, (enrollment, _previous_writer)))) = state;
            let tracked mut token = token;
            let ghost before = points.hist();
            let ghost latest = authority@.0;
            let ghost points_before = points;
            proof {
                authority.agree(&token);
                points.get_timestamp_monotonic(view@, token@.2);
                assert(points.get_timestamp(view@).unwrap() >= latest);
                assert(authority@.1);
            }
            let ghost incoming = view@;
            let tracked returned_writer;
            proof {
                returned_writer = if writer.is_some() {
                    let tracked lease = writer.tracked_unwrap();
                    let tracked (parked, seen) = lease.park(self.id(), latest, *view);
                    *view = seen;
                    Some(parked)
                } else {
                    None
                };
            }
            let tracked returned_reader;
            proof {
                returned_reader = if reader.is_some() {
                    let tracked lease = reader.tracked_unwrap();
                    let tracked (parked, seen) = lease.into_flag(self.id(), latest, *view);
                    *view = seen;
                    Some(parked)
                } else {
                    None
                };
            }
            let ghost before_release = view@;
            let Ghost(store) = self.native.store(false, Ordering::Release, Tracked(view), Tracked(&mut points));
            proof {
                assert(latest < store.timestamp);
                released = store;
                let ghost prior = token@.5;
                let ghost reader_id = token@.3;
                let ghost reader_entry = reader_release_entry(returned_reader);
                let ghost end = match &returned_writer {
                    Some(parked) => Some(parked.value().writer()@.end),
                    None => None,
                };
                let ghost release_entry = (reader_entry.0, reader_entry.1, end);
                let ghost next_pub = match release_entry.1 {
                    Some((p, _, _)) => Some(p),
                    None => None,
                };
                let ghost unlocked = (store.timestamp, false, store.message_view, reader_id, token@.4, next_pub);
                authority.update(&mut token, unlocked);
                assert forall|ts: nat| #[trigger] points.hist().contains_timestamp(ts) implies ts <= store.timestamp by {
                    if ts != store.timestamp {
                        assert(before.contains_timestamp(ts));
                    }
                }
                assert forall|at: nat| #[trigger] points.hist().get_value(at) == Some(false)
                    && at != store.timestamp implies points.hist().contains_timestamp(at + 1) by {
                    assert(before.get_value(at) == Some(false));
                    assert(at != latest);
                    assert(before.contains_timestamp(at + 1));
                }
                if returned_reader.is_some() {
                    let ghost parked = returned_reader.unwrap();
                    if parked.1.1.is_some() {
                        assert(store.message_view.contains(parked.1.1.unwrap().thread_view()));
                    } else {
                        ThreadView::contains_trans(store.message_view, before_release, parked.1.0@.seen);
                    }
                }
                ThreadView::contains_trans(view@, before_release, incoming);
                if returned_writer.is_some() {
                    let parked = returned_writer.unwrap();
                    assert(parked.thread_view() == before_release);
                    assert(store.message_view.contains(parked.thread_view()));
                    assert(parked.value().valid());
                }
                if exclusive.is_some() {
                    checkout.update(exclusive.tracked_borrow_mut(), Some((store.timestamp, view@)));
                }
                let ghost positions = if log.monotonic() && next_pub.is_some() {
                    let start = if prior.is_some() { prior.unwrap() } else { 0int };
                    Set::<int>::range(start, next_pub.unwrap())
                } else {
                    Set::empty()
                };
                broadcast use vstd::set_lib::range_set_properties;
                let tracked pub_pair = log.publish(
                    (store.timestamp, Ghost(release_entry)), store.message_view, positions, &mut tip, &mut views,
                );
                let tracked entry = pub_pair.0.get();
                let tracked view_tok = pub_pair.1.get();
                let tracked passed = pub_pair.2.get();
                assert forall |ts: nat| #[trigger] views.value().contains_key(ts) implies {
                    &&& points.hist().get(ts) == Some((false, views.value()[ts]))
                    &&& points.get_timestamp(views.value()[ts]) matches Some(t) && t >= ts
                } by {
                    if ts == store.timestamp {
                        assert(views.value()[ts] == store.message_view);
                        assert(view@ == store.message_view);
                    } else {
                        assert(before.get(ts) == Some((false, views.value()[ts])));
                    }
                };
                receipt = FlagReleased::mint(&authority, token@.3, latest, points_before, points, before_release, view@, store, &log, entry, view_tok, passed, prior);
                state = ((points, (log, (tip, (views, checkout)))), ((authority, Some(token)), (returned_reader, (enrollment, returned_writer))));
            }
        });
        (Ghost(released), Tracked(receipt))
    }
}

}

#[verus_verify]
#[inline(always)]
#[verus_spec(acquired =>
    with Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(shared): Tracked<Option<&Checkout>>,
        Tracked(receipt): Tracked<Option<&ReaderEnrollment>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(prev_release): Tracked<Option<&FlagReleased>>
        -> out: (Tracked<Option<ConsumerRight>>, Tracked<Option<FlagRefused>>, Tracked<Option<Checkout>>)
    requires
        idle matches Some(token) ==> claim.reader_role()
            && token.valid(claim.checkout_id(), claim.release_history()),
        !claim.writer_role(), claim.ready(), claim.initial_reader_view().is_none(),
        claim.reader_role() && idle.is_none() ==> (shared matches Some(pass)
            && pass.id() == claim.checkout_id() && pass@.is_none()),
        receipt matches Some(enrollment) ==> enrollment.id() == claim.enrollment_id()
            && enrollment.parking_id().is_none(),
        claim.reader_role() ==> receipt.is_some(),
        prev_release matches Some(rel) ==> {
            &&& rel.flag() == claim.id()
            &&& rel.history() == claim.release_history()
            &&& (claim.monotonic_reader() ==> rel.monotonic())
            &&& old(view)@.contains(rel.store().message_view)
        },
    ensures
        out.2@.is_some() == idle.is_some(),
        idle matches Some(token) ==> {
            &&& acquired
            &&& out.2@.unwrap().id() == claim.checkout_id()
            &&& out.2@.unwrap()@.is_none()
            &&& out.0@.unwrap().2 matches Some(lease)
            &&& lease.physical()@.published == token.published()
        },
        final(view)@.contains(old(view)@),
        acquired == out.0@.is_some(),
        acquired ==> (out.0@ matches Some(right) && {
            &&& belongs_to(right, claim.id())
            &&& right.1@ == final(view)@
            &&& (right.2 matches Some(lease) ==> right.0@.5 == Some(lease.physical()@.published))
            &&& !claim.reader_role() ==> right.2.is_none()
            &&& receipt.is_some() ==> {
                &&& right.0@.3 == receipt.unwrap()@
                &&& right.0@.4.is_none()
                &&& receipt.unwrap()@ matches Some(id) ==> (right.2 matches Some(lease)
                    && lease.physical().id() == id && claim.reader_head() == Some(lease.head()))
            }
            &&& (claim.monotonic_reader() ==> (
                prev_release matches Some(rel) ==> (
                    rel.spsc_progress() matches Some((prev_pub, _, _)) ==> (
                        right.2 matches Some(lease)
                            ==> prev_pub <= lease.physical()@.published
                    )
                )
            ))
        }),
        acquired == out.1@.is_none(),
        !acquired ==> (out.1@ matches Some(refusal)
            && refusal.flag() == claim.id() && refusal.cell() == claim.loc()
            && refusal.attempted(old(view)@, final(view)@)),
    opens_invariants [claim.namespace()]
    no_unwind
)]
pub(super) fn try_acquire_claim_at(claim: &QueueClaim) -> bool {
    proof! { use_type_invariant(claim); }
    let (acquired, _right, _refused, _exclusive) = verus_exec_expr! {
        claim.try_take_with_at(Tracked(view), Tracked(shared), Tracked(receipt), Tracked(idle), Tracked(prev_release), Tracked(None))
    };
    proof_with! { |= (_right, _refused, _exclusive) }
    acquired
}

#[verus_verify]
#[inline(always)]
#[allow(
    clippy::needless_lifetimes,
    reason = "explicit lifetime ties the returned unwind guard to the claim reference"
)]
#[verus_spec(guard =>
    requires
        !claim.writer_role(),
        claim.ready(),
    ensures
        !guard.active(),
        guard.id() == claim.id(),
        guard.flag_cell() == claim.loc(),
        guard.checkout_id() == claim.checkout_id(),
        guard.reader_role() == claim.reader_role(),
        guard.namespace() == claim.namespace(),
        guard.release_history() == claim.release_history(),
        guard.monotonic_reader() == claim.monotonic_reader(),
    opens_invariants none
    no_unwind
)]
pub(super) fn guard_acquired_claim<'a>(claim: &'a QueueClaim) -> ConsumerLock<'a> {
    proof! { use_type_invariant(claim); }
    verus_exec_expr! { ConsumerLock { cell: claim, right: Tracked(None) } }
}

#[verus_verify]
#[inline(always)]
#[allow(
    clippy::needless_lifetimes,
    reason = "erased tracked borrow parameters require an explicit lifetime on the returned guard"
)]
#[verus_spec(guard =>
    with Tracked(shared): Tracked<Option<&Checkout>>, Tracked(receipt): Tracked<Option<&ReaderEnrollment>>
        -> refused: Tracked<Option<FlagRefused>>
    requires
        !claim.writer_role(), claim.ready(), claim.initial_reader_view().is_none(),
        claim.reader_role() ==> (shared matches Some(pass)
            && pass.id() == claim.checkout_id() && pass@.is_none()),
        receipt matches Some(enrollment) ==> enrollment.id() == claim.enrollment_id()
            && enrollment.parking_id().is_none(),
        claim.reader_role() ==> receipt.is_some(),
    ensures
        guard is Some ==> {
            let lock = guard.unwrap();
            &&& lock.active()
            &&& lock.id() == claim.id()
            &&& lock.flag_cell() == claim.loc()
            &&& lock.namespace() == claim.namespace()
            &&& lock.release_history() == claim.release_history()
            &&& lock.monotonic_reader() == claim.monotonic_reader()
            &&& lock.held_right() matches Some(right) && {
                &&& belongs_to(right, claim.id())
                &&& !claim.reader_role() ==> right.2.is_none()
                &&& receipt.is_some() ==> {
                    &&& right.0@.3 == receipt.unwrap()@
                    &&& right.0@.4.is_none()
                    &&& receipt.unwrap()@ matches Some(id) ==> (right.2 matches Some(lease)
                        && lease.physical().id() == id && claim.reader_head() == Some(lease.head()))
                }
            }
        },
        guard is None ==> (refused@ matches Some(refusal)
            && refusal.flag() == claim.id() && refusal.cell() == claim.loc()),
    opens_invariants [claim.namespace()]
    no_unwind
)]
pub(super) fn try_lock_claim<'a>(claim: &'a QueueClaim) -> Option<ConsumerLock<'a>> {
    proof! { use_type_invariant(claim); }
    let (acquired, right, _refused) = verus_exec_expr! {
        claim.try_take_with(Tracked(shared), Tracked(receipt))
    };
    let guard = if acquired {
        Some(ConsumerLock { cell: claim, right })
    } else {
        None
    };
    proof_with! { |= _refused }
    guard
}
