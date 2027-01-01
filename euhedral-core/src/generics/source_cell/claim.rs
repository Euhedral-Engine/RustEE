// verus: proven
//! The claim moves the unique access permission to a guard until release.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_view_history;

pub type Permit = GhostVar<Option<nat>>;
type Key = (AtomicPointsTo<usize>, Loc);
type Authority = GhostVarAuth<Option<nat>>;
type Shared = (AtomicPointsTo<usize>, (Authority, Option<Permit>));

struct Claim;

impl InvariantPredicate<Key, Shared> for Claim {
    open spec fn inv(key: Key, state: Shared) -> bool {
        let h = state.0.hist();
        let active = state.1.0@;
        &&& state.0.loc() == key.0.loc() && state.1.0.id() == key.1
        &&& active.is_none() == state.1.1.is_some()
        &&& state.1.1 matches Some(p) ==> p.id() == key.1
        &&& active matches Some(t) ==> h.is_max_timestamp(t) && h.value(t) != 0
        &&& forall|t: nat| #[trigger] h.get_value(t) == Some(0usize) && !h.contains_timestamp(t + 1)
            ==> active.is_none() && h.is_max_timestamp(t)
    }
}

pub struct Gate {
    inside: PAtomicWeakUsize,
    #[allow(dead_code, reason = "erased claim permission")]
    inv: Tracked<ObjectiveInvariant<Key, Shared, Claim>>,
}

pub type Attempt = (Ghost<(AtomicPointsTo<usize>, AtomicPointsTo<usize>, UpdateData, usize)>, Tracked<Option<Permit>>);
pub type Release = Ghost<(AtomicPointsTo<usize>, AtomicPointsTo<usize>, StoreData, ThreadView)>;

impl Gate {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.inv@.constant().0.loc() == self.inside.loc()
    }

    pub closed spec fn location(&self) -> CellId { self.inside.loc() }

    pub closed spec fn holds(&self, permit: Permit, view: ThreadView) -> bool {
        let pt = self.inv@.constant().0;
        &&& permit.id() == self.inv@.constant().1
        &&& permit@.is_some()
        &&& pt.get_timestamp(view).is_some()
        &&& pt.get_timestamp(view).unwrap() >= permit@.unwrap()
    }

    pub proof fn retain_claim(&self, permit: Permit, before: ThreadView, after: ThreadView)
        requires self.holds(permit, before), after.contains(before),
        ensures self.holds(permit, after),
    {
        self.inv@.constant().0.get_timestamp_monotonic(after, before);
    }

    #[inline]
    pub const fn new() -> Self {
        let (inside, Tracked(pt), _, Ghost(first)) = PAtomicWeakUsize::new(0);
        let tracked (auth, permit) = GhostVarAuth::new(None);
        let tracked inv = ObjectiveInvariant::new((pt, permit.id()), (pt, (auth, Some(permit))), 0);
        Gate { inside, inv: Tracked(inv) }
    }

    pub open spec fn claimed(&self, token: usize, result: Result<(), bool>, witness: Attempt,
        before: ThreadView, after: ThreadView) -> bool {
        let (prior, next, up, value) = witness.0@;
        &&& prior.loc() == self.location()
        &&& up.weak == Some(false)
        &&& up.success_order == Ordering::SeqCst && up.failure_order == Some(Ordering::SeqCst)
        &&& after.contains(before)
        &&& after.contains(up.load_message_view)
        &&& match result {
            Ok(()) => {
                &&& value == 0
                &&& update_success(prior, next, before, after, 0usize, token, Ordering::SeqCst, up)
                &&& prior.hist().is_max_timestamp(up.load_timestamp)
                &&& witness.1@ matches Some(p) && self.holds(p, after) && p@ == Some(up.load_timestamp + 1)
            },
            Err(nested) => {
                &&& value != 0 && nested == (value == token) && witness.1@.is_none()
                &&& update_fail(prior, next, before, after, value, Ordering::SeqCst, up)
            },
        }
    }

    pub open spec fn returned(&self, permit: Permit, before: ThreadView, receipt: Release) -> bool {
        let (prior, next, write, after) = receipt@;
        &&& prior.loc() == self.location()
        &&& write.order == Ordering::Release
        &&& store_release(prior, next, before, after, 0usize, write.timestamp, write.message_view)
        &&& prior.hist().is_max_timestamp(permit@.unwrap())
        &&& write.timestamp > permit@.unwrap()
        &&& next.hist().is_max_timestamp(write.timestamp)
    }

    #[inline]
    fn acquire(&self, token: usize, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((result, witness): (Result<(), bool>, Attempt))
        requires token != 0,
        ensures self.claimed(token, result, witness, old(view)@, final(view)@),
    {
        proof { use_type_invariant(self); }
        let result;
        let ghost receipt;
        let tracked access;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost prior = state.0;
            let (cas, Ghost(up)) = self.inside.compare_exchange(
                0, token, Ordering::SeqCst, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut state.0),
            );
            match cas {
                Ok(_) => {
                    result = Ok(());
                    proof {
                        let t = up.load_timestamp;
                        let h = prior.hist();
                        assert(h.get_value(t) == Some(0usize));
                        assert(h.is_max_timestamp(t));
                        let tracked mut permission = state.1.1.tracked_take();
                        state.1.0.update(&mut permission, Some(t + 1));
                        let next = state.0.hist();
                        assert forall|i: nat| #[trigger] next.contains_timestamp(i) implies i <= t + 1 by {
                            if i != t + 1 { assert(h.contains_timestamp(i)); }
                        }
                        assert forall|i: nat| #[trigger] next.get_value(i) == Some(0usize) implies next.contains_timestamp(i + 1) by {
                            assert(h.get_value(i) == Some(0usize));
                            if i < t { assert(h.contains_timestamp(i + 1)); }
                        }
                        self.inv@.constant().0.get_timestamp_loc(state.0, view@);
                        access = Some(permission);
                        receipt = (prior, state.0, up, 0usize);
                    }
                },
                Err(holder) => {
                    result = Err(holder == token);
                    proof {
                        access = None;
                        receipt = (prior, state.0, up, holder);
                    }
                },
            }
        });
        (result, (Ghost(receipt), Tracked(access)))
    }

    #[inline]
    fn unlock(&self, Tracked(view): Tracked<&mut ViewSeen>, Tracked(permit): Tracked<Permit>)
        -> (receipt: Release)
        requires self.holds(permit, old(view)@),
        ensures self.returned(permit, old(view)@, receipt), receipt@.3 == final(view)@,
    {
        proof { use_type_invariant(self); }
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost prior = state.0;
            let Ghost(write) = self.inside.store(0, Ordering::Release, Tracked(&mut *view), Tracked(&mut state.0));
            proof {
                state.1.0.agree(&permit);
                self.inv@.constant().0.get_timestamp_loc(prior, old(view)@);
                let t = write.timestamp;
                assert(t > permit@.unwrap());
                let h = prior.hist();
                let next = state.0.hist();
                assert forall|i: nat| #[trigger] next.contains_timestamp(i) implies i <= t by {
                    if i != t { assert(h.contains_timestamp(i)); }
                }
                assert forall|i: nat| #[trigger] next.get_value(i) == Some(0usize) && i != t implies next.contains_timestamp(i + 1) by {
                    assert(h.get_value(i) == Some(0usize));
                    assert(h.contains_timestamp(i + 1));
                }
                let tracked mut permission = permit;
                state.1.0.update(&mut permission, None);
                state.1.1 = Some(permission);
                receipt = (prior, state.0, write, view@);
            }
        });
        Ghost(receipt)
    }
}

} // verus!

#[verus_verify]
impl Gate {
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Attempt
        requires token != 0,
        ensures self.claimed(token, result, witness, old(view)@, final(view)@),
    )]
    pub fn claim(&self, token: usize) -> Result<(), bool> {
        let (result, _witness) = verus_exec_expr! { self.acquire(token, Tracked(view)) };
        proof_with! { |= _witness }
        result
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(permit): Tracked<Permit> -> receipt: Release
        requires self.holds(permit, old(view)@),
        ensures self.returned(permit, old(view)@, receipt), receipt@.3 == final(view)@,
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof receipt is paired with the unit result"
    )]
    pub fn release(&self) {
        let _receipt = verus_exec_expr! { self.unlock(Tracked(view), Tracked(permit)) };
        proof_with! { |= _receipt }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(permit): Tracked<Permit>
            -> receipt: (Release, Ghost<Event>)
        requires self.holds(permit, old(view)@),
        ensures self.returned(permit, old(view)@, receipt.0), final(view)@.contains(receipt.0@.3),
            receipt.1@.occurred(), receipt.1@.execution() == execution(), receipt.1@.kind() == EventKind::Fence,
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof receipt is paired with the unit result"
    )]
    pub fn release_seq_cst(&self) {
        let _receipt = verus_exec_expr! { self.unlock(Tracked(&mut *view), Tracked(permit)) };
        let mut order = LocalOrder::begin();
        let (_event, _) = verus_exec_expr! { fence_sc(&mut order, Tracked(view)) };
        proof_with! { |= (_receipt, _event) }
        ()
    }
}
