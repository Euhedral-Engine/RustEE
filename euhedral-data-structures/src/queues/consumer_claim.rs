// verus: proven
//! Native consumer claims and their exclusive release permission.

use super::consumer_reader::{ParkedReader, ReaderEnrollment, ReaderLease};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, PAtomicWeakBool, StoreData, UpdateData,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {euhedral_weak_memory::atomic_weak::group_view_history, euhedral_weak_memory::thread_view::group_thread_view_axioms};

pub open spec fn claim_namespace() -> int { 0 }

type Latest = (nat, bool, ThreadView, Option<Loc>);
pub(super) type Claim = GhostVar<Latest>;
type ClaimAttempt = (bool, Tracked<Option<Claim>>, Ghost<(UpdateData, AtomicHistory<bool>)>, Tracked<Option<ReaderLease>>);
type Enrollment = (GhostVarAuth<Option<Loc>>, Option<ReaderEnrollment>);
type State = (
    AtomicPointsTo<bool>,
    ((GhostVarAuth<Latest>, Option<Claim>), (Option<ParkedReader>, Enrollment)),
);
type ClaimKey = (CellId, Loc, Option<CellId>, Loc);

struct ClaimPredicate;

impl InvariantPredicate<ClaimKey, State> for ClaimPredicate {
    closed spec fn inv(key: ClaimKey, state: State) -> bool {
        let (points, ((authority, available), (reader, (enrolled, pending)))) = state;
        let (latest, locked, view, reader_id) = authority@;
        let history = points.hist();
        &&& points.loc() == key.0
        &&& authority.id() == key.1
        &&& history.is_max_timestamp(latest)
        &&& history.get(latest) == Some((locked, view))
        &&& points.get_timestamp(view).is_some()
        &&& points.get_timestamp(view).unwrap() >= latest
        &&& closed_free_messages(history, latest)
        &&& locked == available.is_none()
        &&& available matches Some(token) ==> token.id() == key.1 && token@ == authority@
        &&& enrolled.id() == key.3 && enrolled@ == reader_id
        &&& pending.is_some() == reader_id.is_none()
        &&& pending matches Some(token) ==> token.id() == key.3 && token@.is_none()
        &&& key.2.is_none() ==> reader_id.is_none()
        &&& reader.is_some() == (!locked && reader_id.is_some())
        &&& reader matches Some((head, returned)) ==> {
            &&& key.2 == Some(head@)
            &&& reader_id == Some(returned.id())
            &&& !returned@.claimed && !returned@.parked
            &&& view.contains(returned@.seen)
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
    invariant: Tracked<ObjectiveInvariant<ClaimKey, State, ClaimPredicate>>,
}

pub(crate) type ConsumerRight = (Claim, ViewSeen);

pub(super) closed spec fn belongs_to(right: ConsumerRight, id: Loc) -> bool {
    right.0.id() == id && right.0@.1 && right.0@.3.is_none() && right.1@.contains(right.0@.2)
}

pub(crate) struct ConsumerLock<'a> {
    cell: &'a QueueClaim,
    #[allow(dead_code, reason = "only the proof accesses the release right")]
    right: Tracked<Option<ConsumerRight>>,
}

impl<'a> ConsumerLock<'a> {
    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        self.cell.wf() && (self.right@ is Some ==> belongs_to(self.right@.unwrap(), self.cell.id()))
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

    #[inline(always)]
    pub(super) fn take_right(&mut self) -> (right: Tracked<ConsumerRight>)
        requires old(self).active(),
        ensures
            belongs_to(right@, old(self).id()),
            final(self).id() == old(self).id(),
            final(self).namespace() == old(self).namespace(),
            !final(self).active(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        Tracked(self.right.borrow_mut().tracked_take())
    }

    #[inline(always)]
    pub(super) fn release(&mut self)
        requires old(self).active(),
        ensures !final(self).active(),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let right = self.take_right();
        self.cell.release_right(right);
    }
}

impl QueueClaim {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.invariant@.constant().0 == self.native.loc()
            && self.namespace() == claim_namespace()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.invariant@.constant().0
    }

    pub closed spec fn id(&self) -> Loc {
        self.invariant@.constant().1
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn reader_head(&self) -> Option<CellId> { self.invariant@.constant().2 }

    pub(super) open spec fn reader_role(&self) -> bool { self.reader_head().is_some() }

    pub(super) closed spec fn enrollment_id(&self) -> Loc { self.invariant@.constant().3 }

    pub(super) fn new() -> (claim: Self)
        ensures claim.namespace() == claim_namespace(), !claim.reader_role(),
    {
        let (claim, _, _) = Self::initialize(false, Ghost(None));
        claim
    }

    #[inline(always)]
    pub(super) fn initialize(held: bool, Ghost(reader_head): Ghost<Option<CellId>>)
        -> ((claim, initial, view): (Self, Tracked<Option<Claim>>, Tracked<ViewSeen>))
        ensures
            claim.namespace() == claim_namespace(), claim.reader_head() == reader_head,
            held == initial@.is_some(),
            held ==> initial@.unwrap().id() == claim.id(),
            held ==> initial@.unwrap()@.1 && initial@.unwrap()@.3.is_none(),
            held ==> view@@.contains(initial@.unwrap()@.2),
    {
        let (native, Tracked(points), Tracked(view), Ghost(at)) = PAtomicWeakBool::new(held);
        let ghost latest = (at, held, view@, None);
        let tracked (authority, token) = GhostVarAuth::new(latest);
        let tracked (available, initial) = if held { (None, Some(token)) } else { (Some(token), None) };
        proof {
            assert(points.hist().get(at) == Some((held, view@)));
            assert(closed_free_messages(points.hist(), at));
        }
        let tracked (enrolled, pending) = GhostVarAuth::new(None);
        let tracked invariant = ObjectiveInvariant::<ClaimKey, State, ClaimPredicate>::new(
            (native.loc(), authority.id(), reader_head, enrolled.id()),
            (points, ((authority, available), (None, (enrolled, Some(pending))))),
            claim_namespace(),
        );
        (Self { native, invariant: Tracked(invariant) }, Tracked(initial), Tracked(view))
    }

    #[inline(always)]
    pub(super) fn try_lock(&self) -> (guard: Option<ConsumerLock<'_>>)
        requires !self.reader_role(),
        ensures guard is Some ==> guard.unwrap().active(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let (acquired, right) = self.try_take();
        if acquired {
            Some(ConsumerLock { cell: self, right })
        } else {
            None
        }
    }

    #[inline(always)]
    pub(super) fn try_take(&self) -> ((acquired, right): (bool, Tracked<Option<ConsumerRight>>))
        requires !self.reader_role(),
        ensures
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.id()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let (acquired, Tracked(claim), _, Tracked(_reader)) = self.try_acquire(Tracked(&mut view), Tracked(None));
        let tracked right = if acquired {
            Some((claim.tracked_unwrap(), view))
        } else {
            None
        };
        (acquired, Tracked(right))
    }

    #[inline(always)]
    pub(super) fn release_right(&self, Tracked(right): Tracked<ConsumerRight>)
        requires belongs_to(right, self.id()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked (claim, mut view) = right;
        self.release(Tracked(claim), Tracked(&mut view), Tracked(None));
    }

    #[inline(always)]
    #[allow(clippy::redundant_pattern_matching, reason = "is_ok is not an atomic operation in Verus")]
    pub(super) fn try_acquire(
        &self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&Claim>>,
    ) -> (out: ClaimAttempt)
        requires live matches Some(token) ==> token.id() == self.id() && token@.1,
        ensures
            live.is_some() ==> !out.0,
            out.0 == out.1@.is_some(),
            out.0 ==> out.1@.unwrap().id() == self.id(),
            out.0 ==> out.1@.unwrap()@.0 == out.2@.0.load_timestamp + 1
                && out.1@.unwrap()@.1 && out.1@.unwrap()@.2 == out.2@.0.store_message_view,
            out.0 ==> out.1@.unwrap()@.3 == ReaderLease::reader_id(out.3@),
            out.0 ==> final(view)@.contains(out.2@.0.store_message_view),
            out.0 ==> final(view)@.contains(out.2@.0.load_message_view),
            out.2@.0.success_order == Ordering::Acquire,
            out.2@.0.failure_order == Some(Ordering::Relaxed),
            out.2@.0.weak == Some(false),
            out.2@.1.get(out.2@.0.load_timestamp) == Some((!out.0, out.2@.0.load_message_view)),
            (!self.reader_role() || !out.0) ==> out.3@.is_none(),
            out.3@ matches Some(reader) ==> {
                &&& reader.matches(self.id(), out.2@.0.load_timestamp + 1)
                &&& !reader.matches(self.id(), out.2@.0.load_timestamp)
                &&& reader.unclaimed()
                &&& self.reader_head() == Some(reader.head())
                &&& final(view)@.contains(reader.required_view())
            },
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let acquired: bool;
        let ghost receipt;
        let tracked mut claim = None;
        let tracked mut acquired_reader = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut points, ((mut authority, mut available), (mut reader, enrollment))) = state;
            let ghost before = points.hist();
            let ghost latest = authority@.0;
            let (result, Ghost(update)) = self.native.compare_exchange(
                false, true, Ordering::Acquire, Ordering::Relaxed,
                Tracked(view), Tracked(&mut points),
            );
            acquired = matches!(result, Ok(_));
            proof {
                receipt = (update, before);
                if acquired {
                    if let Some(live) = live {
                        authority.agree(live);
                        assert(authority@.1);
                    }
                    assert(before.get_value(update.load_timestamp) == Some(false));
                    assert(!before.contains_timestamp(update.load_timestamp + 1));
                    assert(closed_free_messages(before, latest));
                    assert(update.load_timestamp == latest);
                    assert(authority@.1 == false);
                    let tracked mut token = available.tracked_unwrap();
                    let ghost written = (latest + 1, true, update.store_message_view, authority@.3);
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
                        let tracked (head, returned) = reader.tracked_unwrap();
                        assert(view@.contains(returned@.seen));
                        let tracked lease = ReaderLease::bind(head@, self.id(), latest + 1, returned);
                        lease.is_stale(self.id(), latest);
                        acquired_reader = Some(lease);
                        reader = None;
                    }
                } else {
                    assert(result == Err(true));
                    assert(before.get(update.load_timestamp) == Some((true, update.load_message_view)));
                }
                state = (points, ((authority, available), (reader, enrollment)));
            }
        });
        (acquired, Tracked(claim), Ghost(receipt), Tracked(acquired_reader))
    }

    proof fn enroll_held(
        &self, tracked state: State, tracked token: &mut Claim, lease: &ReaderLease,
    ) -> (tracked out: (State, ReaderEnrollment))
        requires
            ClaimPredicate::inv(self.invariant@.constant(), state),
            self.reader_role(), old(token).id() == self.id(), old(token)@.1, old(token)@.3.is_none(),
            lease.matches(self.id(), old(token)@.0), lease.unclaimed(), self.reader_head() == Some(lease.head()),
        ensures
            ClaimPredicate::inv(self.invariant@.constant(), out.0),
            final(token).id() == old(token).id(),
            final(token)@ == (old(token)@.0, true, old(token)@.2, Some(lease.physical().id())),
            out.1.id() == self.enrollment_id(), out.1@ == Some(lease.physical().id()),
    {
        let tracked (points, ((mut authority, available), (reader, (mut enrolled, pending)))) = state;
        authority.agree(token);
        assert(reader.is_none() && available.is_none());
        let tracked mut initialized = pending.tracked_unwrap();
        let ghost (stamp, held, seen, _) = authority@;
        let ghost reader_id = lease.physical().id();
        authority.update(token, (stamp, held, seen, Some(reader_id)));
        enrolled.update(&mut initialized, Some(reader_id));
        ((points, ((authority, available), (reader, (enrolled, None)))), initialized)
    }

    /// Enrolls the initialized reader in an already-held consumer role.
    #[inline(always)]
    #[allow(dead_code, reason = "the typed constructor supplies the physical reader")]
    pub(super) fn enroll_reader(
        &self, Tracked(token): Tracked<&mut Claim>, Tracked(lease): Tracked<&ReaderLease>,
    ) -> (receipt: Tracked<ReaderEnrollment>)
        requires
            self.reader_role(), old(token).id() == self.id(), old(token)@.1, old(token)@.3.is_none(),
            lease.matches(self.id(), old(token)@.0), lease.unclaimed(), self.reader_head() == Some(lease.head()),
        ensures
            final(token).id() == old(token).id(),
            final(token)@ == (old(token)@.0, true, old(token)@.2, Some(lease.physical().id())),
            receipt@.id() == self.enrollment_id(), receipt@@ == Some(lease.physical().id()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked receipt;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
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
        requires initial matches Some((token, lease)) ==> {
            &&& self.reader_role() &&& token.id() == self.id() &&& token@.1 &&& token@.3.is_none()
            &&& lease.matches(self.id(), token@.0) &&& lease.unclaimed() &&& self.reader_head() == Some(lease.head())
        },
        ensures
            out@.is_some() == initial.is_some(),
            initial matches Some((original, previous)) ==> out@ matches Some((token, lease, receipt)) && {
                &&& token.id() == original.id() &&& lease == previous
                &&& token@ == (original@.0, true, original@.2, Some(lease.physical().id()))
                &&& receipt.id() == self.enrollment_id() &&& receipt@ == Some(lease.physical().id())
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked enrolled;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            proof {
                enrolled = if initial.is_some() {
                    let tracked (mut token, lease) = initial.tracked_unwrap();
                    let tracked (next, receipt) = self.enroll_held(state, &mut token, &lease);
                    state = next;
                    Some((token, lease, receipt))
                } else {
                    None
                };
            }
        });
        Tracked(enrolled)
    }

    #[inline(always)]
    #[allow(dead_code, reason = "checked consumer issuance clients authenticate the enrollment")]
    pub(super) fn authenticate_reader(
        &self, Tracked(token): Tracked<&Claim>, Tracked(receipt): Tracked<&ReaderEnrollment>,
    )
        requires token.id() == self.id(), token@.1, receipt.id() == self.enrollment_id(),
        ensures token@.3 == receipt@,
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            proof {
                state.1.0.0.agree(token);
                state.1.1.1.0.agree(receipt);
            }
        });
    }

    #[inline(always)]
    pub(super) fn release(
        &self, Tracked(token): Tracked<Claim>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(reader): Tracked<Option<ReaderLease>>,
    )
        -> (released: Ghost<StoreData>)
        requires
            token.id() == self.id(), token@.1, old(view)@.contains(token@.2),
            self.reader_role() ==> ReaderLease::reader_id(reader) == token@.3,
            reader matches Some(lease) ==> self.reader_role() && lease.matches(self.id(), token@.0)
                && lease.unclaimed() && self.reader_head() == Some(lease.head())
                && old(view)@.contains(lease.required_view()),
        ensures
            released@.order == Ordering::Release,
            released@.timestamp > token@.0,
            final(view)@ == released@.message_view,
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost released;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut points, ((mut authority, _available), (_previous_reader, enrollment))) = state;
            let tracked mut token = token;
            let ghost before = points.hist();
            let ghost latest = authority@.0;
            proof {
                authority.agree(&token);
                points.get_timestamp_monotonic(view@, token@.2);
                assert(points.get_timestamp(view@).unwrap() >= latest);
                assert(authority@.1);
            }
            let ghost incoming = view@;
            let Ghost(store) = self.native.store(false, Ordering::Release, Tracked(view), Tracked(&mut points));
            proof {
                assert(latest < store.timestamp);
                released = store;
                let ghost reader_id = token@.3;
                let ghost unlocked = (store.timestamp, false, store.message_view, reader_id);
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
                let tracked returned = if reader.is_some() {
                    let tracked lease = reader.tracked_unwrap();
                    let tracked parked = lease.park(self.id(), latest);
                    ThreadView::contains_trans(store.message_view, incoming, parked.1@.seen);
                    Some(parked)
                } else {
                    None
                };
                state = (points, ((authority, Some(token)), (returned, enrollment)));
            }
        });
        Ghost(released)
    }
}

}
