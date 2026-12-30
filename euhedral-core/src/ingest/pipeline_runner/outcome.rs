// verus: proven
//! A chain owns the only publication right. A successful take consumes it.

use super::cell::{Permission, create, exchange};
use core::sync::atomic::Ordering;
use euhedral_data_structures::sync::Owned;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewAt;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_view_history;

pub(super) const EMPTY: u8 = 0;
pub(super) const WRITING: u8 = 1;
pub(super) const SET: u8 = 2;
pub(super) const TAKING: u8 = 3;
#[allow(dead_code, reason = "logical phase after taking")]
pub(super) const TAKEN: u8 = 4;

type Phase<T> = (u8, nat, Option<T>);
type Transition<T> = (Option<T>, Tracked<Option<Taken<T>>>, Tracked<Option<Published<T>>>, bool);
pub(super) type Right<T> = GhostVar<Phase<T>>;
pub(super) type Grant<T> = (Right<T>, GhostVarAuth<Option<T>>, GhostVar<Option<T>>);
pub(super) type Taken<T> = (Right<T>, GhostVarAuth<Option<T>>);
pub(super) type Published<T> = GhostVar<Option<T>>;
type Key = (CellId, Loc, Loc, Loc);
type State<T> = (AtomicPointsTo<u8>, (GhostVarAuth<Phase<T>>,
    (Option<ViewAt<Permission<T>>>, Option<Taken<T>>)));
struct Protocol;

spec fn frontier(h: AtomicHistory<u8>, phase: u8, last: nat) -> bool {
    &&& h.contains_timestamp(last)
    &&& h.value(last) == if phase == TAKEN { EMPTY } else { phase }
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) ==> {
        &&& t <= last
        &&& phase == EMPTY ==> t == last
        &&& h.value(t) == SET ==> phase >= SET && (t == last || h.contains_timestamp(t + 1))
    }
}

proof fn advance(h: AtomicHistory<u8>, phase: u8, last: nat, t: nat, m: ThreadView)
    requires frontier(h, phase, last), last < t, phase < TAKEN, phase == SET ==> t == last + 1,
    ensures frontier(h.insert(t, if phase == TAKING { EMPTY } else { (phase+1) as u8 }, m),
        (phase+1) as u8, t),
{
    let next = h.insert(t, if phase == TAKING { EMPTY } else { (phase+1) as u8 }, m);
    assert forall|u: nat| #[trigger] next.contains_timestamp(u) implies {
        &&& u <= t
        &&& next.value(u) == SET ==> phase + 1 >= SET && (u == t || next.contains_timestamp(u + 1))
    } by {
        if u != t {
            assert(h.contains_timestamp(u));
            assert(h.value(u) == next.value(u));
        }
    }
}

impl<T> InvariantPredicate<Key, State<T>> for Protocol {
    closed spec fn inv(k: Key, s: State<T>) -> bool {
        let h = s.0.hist();
        let (phase, last, value) = s.1.0@;
        let available = s.1.1.0;
        let right = s.1.1.1;
        &&& s.0.loc() == k.0
        &&& s.1.0.id() == k.2
        &&& phase <= TAKEN
        &&& value.is_some() == (phase >= SET)
        &&& frontier(h, phase, last)
        &&& right.is_some() == (phase == SET)
        &&& right matches Some(r) ==> r.0.id() == k.2 && r.0@ == s.1.0@
            && r.1.id() == k.3 && r.1@ == value
        &&& available.is_some() == (phase == EMPTY || phase == SET || phase == TAKEN)
        &&& available matches Some(at) ==> {
            let p = at.value();
            &&& h.thread_view(last).contains(at.thread_view())
            &&& p.id() == k.1
            &&& p.value() == if phase == SET { value } else { None }
            &&& p.fraction() == 1real
            &&& h.thread_view(last).contains(p.thread_view())
        }
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) struct Slot<T> {
    state: PAtomicWeakU8,
    value: Owned<Option<T>>,
    #[allow(dead_code, reason = "erased publication protocol")]
    invariant: Tracked<ObjectiveInvariant<Key, State<T>, Protocol>>,
}

impl<T> Slot<T> {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        &&& self.invariant@.constant().0 == self.state.loc()
        &&& self.invariant@.constant().1 == self.value.id()
    }

    pub(super) closed spec fn owns(&self, right: Right<T>, phase: u8, value: Option<T>) -> bool {
        &&& right.id() == self.invariant@.constant().2
        &&& right@.0 == phase
        &&& right@.2 == value
    }

    pub(super) closed spec fn fresh(&self, grant: Grant<T>) -> bool {
        &&& self.owns(grant.0, EMPTY, None)
        &&& grant.1.id() == self.invariant@.constant().3
        &&& grant.1.id() == grant.2.id()
    }

    pub(super) closed spec fn published(&self, receipt: Published<T>, value: T) -> bool {
        receipt.id() == self.invariant@.constant().3 && receipt@ == Some(value)
    }

    pub(super) closed spec fn taken(&self, receipt: Taken<T>, value: Option<T>) -> bool {
        &&& self.owns(receipt.0, TAKEN, value)
        &&& receipt.1.id() == self.invariant@.constant().3
        &&& receipt.1@ == value
    }

    pub(super) proof fn same_result(&self, tracked sent: &Published<T>, tracked received: &Taken<T>,
        value: T, result: Option<T>)
        requires self.published(*sent, value), self.taken(*received, result),
        ensures result == Some(value),
    {
        received.1.agree(sent);
    }

    pub(super) fn new() -> (out: (Self, Tracked<Grant<T>>))
        ensures out.0.fresh(out.1@),
    {
        let (cell, Tracked(access)) = create(None);
        let tracked (permission, seen) = access;
        let tracked (at, seen) = ViewAt::new_incl(permission, seen);
        let (state, Tracked(points), Tracked(initial), Ghost(first)) =
            PAtomicWeakU8::new_incl(EMPTY, Tracked(seen));
        let tracked (auth, right) = GhostVarAuth::new((EMPTY, first, None::<T>));
        let tracked (identity, witness) = GhostVarAuth::new(None::<T>);
        let ghost key = (state.loc(), cell.id(), auth.id(), identity.id());
        let tracked contents = (points, (auth, (Some(at), None)));
        proof {
            let h = points.hist();
            assert forall|t: nat| #[trigger] h.contains_timestamp(t) implies t == first by {
                assert(h.contains_timestamp(first));
            }
            assert(Protocol::inv(key, contents));
        }
        let tracked inv = ObjectiveInvariant::<_, _, Protocol>::new(key, contents, 0);
        (Slot { state, value: cell, invariant: Tracked(inv) }, Tracked((right, identity, witness)))
    }

    #[inline]
    pub(super) fn reset(&mut self) -> (right: Tracked<Grant<T>>)
        ensures final(self).fresh(right@),
    {
        let (fresh, grant) = Self::new();
        *self = fresh;
        grant
    }

    #[inline]
    pub(super) fn is_set(&self) -> (result: (bool, Ghost<(AtomicHistory<u8>, nat)>))
        ensures result.1@.0.contains_timestamp(result.1@.1),
            result.0 == (result.1@.0.value(result.1@.1) == SET),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let read;
        let ghost receipt;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let (v, Ghost(load)) = self.state.load(Ordering::Acquire, Tracked(&mut view), Tracked(&inner.0));
            read = v;
            proof { receipt = (inner.0.hist(), load.timestamp); }
        });
        (read == SET, Ghost(receipt))
    }

    #[inline]
    pub(super) fn take(&self) -> (result: (Option<T>, Tracked<Option<Taken<T>>>))
        ensures
            result.0.is_some() == result.1@.is_some(),
            result.1@ matches Some(r) ==> self.taken(r, result.0),
    {
        let (prior, receipt, _, _) = self.change(None, Tracked(None));
        (prior, receipt)
    }

    #[inline(always)]
    fn change(&self, value: Option<T>, Tracked(grant): Tracked<Option<Grant<T>>>)
        -> (result: Transition<T>)
        requires
            value.is_some() == grant.is_some(),
            grant matches Some(r) ==> self.fresh(r),
        ensures
            value.is_some() ==> result.3 && result.0.is_none() && result.1@.is_none()
                && result.2@.is_some() && self.published(result.2@.unwrap(), value.unwrap()),
            value.is_none() ==> result.0.is_some() == result.1@.is_some(),
            result.1@ matches Some(r) ==> self.taken(r, result.0),
    {
        proof { use_type_invariant(self); }
        let publishing = value.is_some();
        let expected = if publishing { EMPTY } else { SET };
        let busy = if publishing { WRITING } else { TAKING };
        let next = if publishing { SET } else { EMPTY };
        let tracked mut view = ViewSeen::new();
        let tracked issued;
        let success;
        let ghost key = self.invariant@.constant();
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (mut auth, (available, right))) = inner;
            let ghost before = points.hist();
            let (read, Ghost(update)) = self.state.compare_exchange(
                expected, busy, Ordering::Acquire, Ordering::Relaxed,
                Tracked(&mut view), Tracked(&mut points),
            );
            proof {
                if publishing { auth.agree(&grant.tracked_borrow().0); }
            }
            match read {
                Ok(_prior) => {
                    success = true;
                    proof {
                        let t = update.load_timestamp;
                        assert(before.get(t) == Some((_prior, update.load_message_view)));
                        assert(before.value(t) == expected);
                        assert(!before.contains_timestamp(t + 1));
                        assert(auth@.1 == t);
                        assert(auth@.0 == expected);
                        assert(available.is_some());
                        assert(view@.contains(update.load_message_view));
                        assert(view@.contains(available.unwrap().value().thread_view()));
                        let tracked (mut token, identity, witness) = if publishing {
                            let tracked (r, mut a, mut v) = grant.tracked_unwrap();
                            a.update(&mut v, value);
                            (r, a, Some(v))
                        } else {
                            let tracked (r, a) = right.tracked_unwrap();
                            (r, a, None)
                        };
                        let old_value = auth@.2;
                        auth.update(&mut token, (busy, t + 1, old_value));
                        issued = Some((available.tracked_unwrap(), token, identity, witness, Ghost(points)));
                        inner = (points, (auth, (None, None)));
                        advance(before, expected, t, t + 1, update.store_message_view);
                        assert(Protocol::inv(key, inner));
                    }
                }
                Err(_prior) => {
                    success = false;
                    proof {
                        assert(before.get(update.load_timestamp) == Some((_prior, update.load_message_view)));
                        assert(!publishing);
                        issued = None;
                        inner = (points, (auth, (available, right)));
                    }
                }
            }
        });
        if !success { return (None, Tracked(None), Tracked(None), false); }
        let tracked (at, mut token, identity, witness, Ghost(snapshot)) = issued.tracked_unwrap();
        let tracked permission = at.into_inner(view);
        let (prior, Tracked(after)) = exchange(&self.value, value, Tracked((permission, view)));
        let tracked (updated, seen) = after;
        let tracked (at, mut seen) = ViewAt::new_incl(updated, seen);
        let tracked receipt;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (mut auth, _)) = inner;
            let ghost before = points.hist();
            let ghost last = auth@.1;
            proof {
                auth.agree(&token);
                assert(points.get_timestamp(view@) == snapshot.get_timestamp(view@));
                assert(points.get_timestamp(seen@).unwrap() >= last);
            }
            let Ghost(store) = self.state.store(next, Ordering::Release, Tracked(&mut seen), Tracked(&mut points));
            proof {
                let t = store.timestamp;
                assert(last < t);
                let phase = if publishing { SET } else { TAKEN };
                auth.update(&mut token, (phase, t, if publishing { value } else { prior }));
                let tracked held;
                if publishing { held = Some((token, identity)); receipt = None; }
                else { held = None; receipt = Some((token, identity)); }
                inner = (points, (auth, (Some(at), held)));
                advance(before, busy, last, t, store.message_view);
                assert(Protocol::inv(key, inner));
            }
        });
        (prior, Tracked(receipt), Tracked(witness), true)
    }
}

} // verus!

// SAFETY: only a successful claimant acquires the full cell permission.
unsafe impl<T: Send> Sync for Slot<T> {}

#[verus_verify]
impl<T> Slot<T> {
    #[inline]
    #[verus_spec(claimed =>
        with Tracked(right): Tracked<Grant<T>> -> published: Tracked<Option<Published<T>>>
        requires self.fresh(right),
        ensures claimed, published@.is_some(), self.published(published@.unwrap(), value),
    )]
    pub(super) fn publish(&self, value: T) -> bool {
        let (_, _, _receipt, claimed) =
            self.change(Some(value), verus_exec_expr! { Tracked(Some(right)) });
        proof_with! { |= _receipt }
        claimed
    }
}
