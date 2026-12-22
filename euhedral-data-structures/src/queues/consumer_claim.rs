// verus: proven
//! Native consumer claims and their exclusive release permission.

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

broadcast use euhedral_weak_memory::atomic_weak::group_view_history;

pub open spec fn claim_namespace() -> int { 0 }

type Latest = (nat, bool, ThreadView);
pub(super) type Claim = GhostVar<Latest>;
type ClaimAttempt = (bool, Tracked<Option<Claim>>, Ghost<(UpdateData, AtomicHistory<bool>)>);
type State = (AtomicPointsTo<bool>, (GhostVarAuth<Latest>, Option<Claim>));

struct ClaimPredicate;

impl InvariantPredicate<(CellId, Loc), State> for ClaimPredicate {
    open spec fn inv(key: (CellId, Loc), state: State) -> bool {
        let (points, (authority, available)) = state;
        let (latest, locked, view) = authority@;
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
    }
}

pub open spec fn closed_free_messages(history: AtomicHistory<bool>, latest: nat) -> bool {
    forall|at: nat| #[trigger] history.get_value(at) == Some(false) && at != latest
        ==> history.contains_timestamp(at + 1)
}

pub(super) struct QueueClaim {
    native: PAtomicWeakBool,
    #[allow(dead_code, reason = "only the proof accesses the claim invariant")]
    invariant: Tracked<ObjectiveInvariant<(CellId, Loc), State, ClaimPredicate>>,
}

pub(crate) type ConsumerRight = (Claim, ViewSeen);

pub(super) closed spec fn belongs_to(right: ConsumerRight, id: Loc) -> bool {
    right.0.id() == id && right.0@.1 && right.1@.contains(right.0@.2)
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

    pub(super) fn new() -> (claim: Self)
        ensures claim.namespace() == claim_namespace(),
    {
        let (claim, _, _) = Self::initialize(false);
        claim
    }

    #[inline(always)]
    pub(super) fn initialize(held: bool)
        -> ((claim, initial, view): (Self, Tracked<Option<Claim>>, Tracked<ViewSeen>))
        ensures
            claim.namespace() == claim_namespace(),
            held == initial@.is_some(),
            held ==> initial@.unwrap().id() == claim.id(),
            held ==> initial@.unwrap()@.1,
            held ==> view@@.contains(initial@.unwrap()@.2),
    {
        let (native, Tracked(points), Tracked(view), Ghost(at)) = PAtomicWeakBool::new(held);
        let ghost latest = (at, held, view@);
        let tracked (authority, token) = GhostVarAuth::new(latest);
        let tracked (available, initial) = if held { (None, Some(token)) } else { (Some(token), None) };
        proof {
            assert(points.hist().get(at) == Some((held, view@)));
            assert(closed_free_messages(points.hist(), at));
        }
        let tracked invariant = ObjectiveInvariant::<(CellId, Loc), State, ClaimPredicate>::new(
            (native.loc(), authority.id()),
            (points, (authority, available)),
            claim_namespace(),
        );
        (Self { native, invariant: Tracked(invariant) }, Tracked(initial), Tracked(view))
    }

    #[inline(always)]
    pub(super) fn try_lock(&self) -> (guard: Option<ConsumerLock<'_>>)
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
        ensures
            acquired == right@.is_some(),
            acquired ==> belongs_to(right@.unwrap(), self.id()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let (acquired, Tracked(claim), _) = self.try_acquire(Tracked(&mut view), Tracked(None));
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
        self.release(Tracked(claim), Tracked(&mut view));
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
            out.0 ==> out.1@.unwrap()@ == (out.2@.0.load_timestamp + 1, true, out.2@.0.store_message_view),
            out.0 ==> final(view)@.contains(out.2@.0.store_message_view),
            out.0 ==> final(view)@.contains(out.2@.0.load_message_view),
            out.2@.0.success_order == Ordering::Acquire,
            out.2@.0.failure_order == Some(Ordering::Relaxed),
            out.2@.0.weak == Some(false),
            out.2@.1.get(out.2@.0.load_timestamp) == Some((!out.0, out.2@.0.load_message_view)),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let acquired: bool;
        let ghost receipt;
        let tracked mut claim = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut points, (mut authority, mut available)) = state;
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
                    let ghost written = (latest + 1, true, update.store_message_view);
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
                } else {
                    assert(result == Err(true));
                    assert(before.get(update.load_timestamp) == Some((true, update.load_message_view)));
                }
                state = (points, (authority, available));
            }
        });
        (acquired, Tracked(claim), Ghost(receipt))
    }

    #[inline(always)]
    pub(super) fn release(&self, Tracked(token): Tracked<Claim>, Tracked(view): Tracked<&mut ViewSeen>)
        -> (released: Ghost<StoreData>)
        requires token.id() == self.id(), token@.1, old(view)@.contains(token@.2),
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
            let tracked (mut points, (mut authority, _available)) = state;
            let tracked mut token = token;
            let ghost before = points.hist();
            let ghost latest = authority@.0;
            proof {
                authority.agree(&token);
                points.get_timestamp_monotonic(view@, token@.2);
                assert(points.get_timestamp(view@).unwrap() >= latest);
                assert(authority@.1);
            }
            let Ghost(store) = self.native.store(false, Ordering::Release, Tracked(view), Tracked(&mut points));
            proof {
                assert(latest < store.timestamp);
                released = store;
                let ghost unlocked = (store.timestamp, false, store.message_view);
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
                state = (points, (authority, Some(token)));
            }
        });
        Ghost(released)
    }
}

}
