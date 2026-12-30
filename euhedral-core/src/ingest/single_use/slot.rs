// verus: proven
//! The available state owns permission to take the original frame.

use super::access::Permission;
use core::sync::atomic::Ordering;
use euhedral_data_structures::sync::Owned;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

broadcast use group_view_history;

const READY: u8 = 0;
const HELD: u8 = 1;
const CLOSED: u8 = 2;

type Access<T> = (Permission<T>, ViewSeen);
type Key<T> = (CellId, Loc, nat, T);
type State<T> = (AtomicPointsTo<u8>, (Option<ViewAt<Permission<T>>>, Ghost<nat>));
struct Protocol;

spec fn contiguous(h: AtomicHistory<u8>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

impl<T> InvariantPredicate<Key<T>, State<T>> for Protocol {
    closed spec fn inv(k: Key<T>, s: State<T>) -> bool {
        let h = s.0.hist();
        let t = s.1.1@;
        &&& s.0.loc() == k.0
        &&& contiguous(h, k.2, t)
        &&& s.1.0.is_some() == (h.value(t) == READY)
        &&& s.1.0 matches Some(at) ==> {
            let p = at.value();
            &&& h.thread_view(t).contains(at.thread_view())
            &&& p.id() == k.1
            &&& p.value() == Some(k.3)
            &&& p.fraction() == 1real
            &&& h.thread_view(t).contains(p.thread_view())
        }
    }
}

proof fn append(h: AtomicHistory<u8>, first: nat, last: nat, read: nat, v: u8, m: ThreadView)
    requires
        contiguous(h, first, last),
        h.contains_timestamp(read),
        !h.contains_timestamp(read + 1),
    ensures
        read == last,
        contiguous(h.insert(read + 1, v, m), first, read + 1),
{
    let next = h.insert(read + 1, v, m);
    assert forall|t: nat| #[trigger] next.contains_timestamp(t) <==> first <= t <= read + 1 by {
        assert(next.contains_timestamp(t) == (h.contains_timestamp(t) || t == read + 1));
    }
}

#[verifier::reject_recursive_types(T)]
pub(super) struct Slot<T> {
    state: PAtomicWeakU8,
    frame: Owned<Option<T>>,
    #[allow(dead_code, reason = "ghost state ties the claim to the frame")]
    invariant: Tracked<ObjectiveInvariant<Key<T>, State<T>, Protocol>>,
}

impl<T> Slot<T> {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        &&& self.invariant@.constant().0 == self.state.loc()
        &&& self.invariant@.constant().1 == self.frame.id()
    }

    pub(super) closed spec fn original(&self) -> T {
        self.invariant@.constant().3
    }

    pub(super) fn new(frame: T) -> (slot: Self)
        ensures slot.original() == frame,
    {
        let (cell, Tracked(access)) = filled(frame);
        let tracked (permission, seen) = access;
        let tracked (at, seen) = ViewAt::new_incl(permission, seen);
        let (state, Tracked(points), Tracked(initial), Ghost(first)) =
            PAtomicWeakU8::new_incl(READY, Tracked(seen));
        let ghost key = (state.loc(), cell.id(), first, frame);
        let tracked contents = (points, (Some(at), Ghost(first)));
        proof {
            let h = points.hist();
            assert forall|t: nat| #[trigger] h.contains_timestamp(t) <==> t == first by {
                assert(h.contains_timestamp(first));
            }
            assert(Protocol::inv(key, contents));
        }
        let tracked inv = ObjectiveInvariant::<_, _, Protocol>::new(key, contents, 0);
        Slot { frame: cell, state, invariant: Tracked(inv) }
    }

    pub(super) closed spec fn holds(&self, token: Access<T>) -> bool {
        &&& token.0.id() == self.frame.id()
        &&& token.0.value().is_none()
        &&& token.0.fraction() == 1real
        &&& token.1@.contains(token.0.thread_view())
    }

    #[inline(always)]
    pub(super) fn take(&self, close: bool) -> (result: (Option<T>, Tracked<Option<Access<T>>>))
        ensures
            result.0.is_some() == result.1@.is_some(),
            result.0 matches Some(frame) ==> frame == self.original() && self.holds(result.1@.unwrap()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let tracked issued;
        let acquired;
        if close {
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (permission, last)) = inner;
            let ghost key = self.invariant@.constant();
            let ghost before = points.hist();
                let (prior, Ghost(update)) = self.state.swap(
                    CLOSED, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut points),
                );
                    acquired = prior == READY;
                    proof {
                        let t = update.load_timestamp;
                        append(before, key.2, last@, t, if close { CLOSED } else { HELD }, update.store_message_view);
                        assert(before.get(t) == Some((prior, update.load_message_view)));
                        assert(before.value(t) == prior);
                        assert(view@.contains(update.load_message_view));
                        if acquired {
                            assert(permission.is_some());
                            assert(view@.contains(permission.unwrap().value().thread_view()));
                        }
                        issued = permission;
                        inner = (points, (None, Ghost(t + 1)));
                        assert(Protocol::inv(key, inner));
                    }
        });
        } else {
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (permission, last)) = inner;
            let ghost key = self.invariant@.constant();
            let ghost before = points.hist();
                let (read, Ghost(update)) = self.state.compare_exchange(
                    READY, HELD, Ordering::SeqCst, Ordering::SeqCst,
                    Tracked(&mut view), Tracked(&mut points),
                );
            match read {
                Ok(prior) => {
                    acquired = prior == READY;
                    proof {
                        let t = update.load_timestamp;
                        append(before, key.2, last@, t, if close { CLOSED } else { HELD }, update.store_message_view);
                        assert(before.get(t) == Some((prior, update.load_message_view)));
                        assert(before.value(t) == prior);
                        assert(view@.contains(update.load_message_view));
                        if acquired {
                            assert(permission.is_some());
                            assert(view@.contains(permission.unwrap().value().thread_view()));
                        }
                        issued = permission;
                        inner = (points, (None, Ghost(t + 1)));
                        assert(Protocol::inv(key, inner));
                    }
                }
                Err(_) => {
                    acquired = false;
                    proof {
                        issued = None;
                        inner = (points, (permission, last));
                    }
                }
            }
        });
        }
        if !acquired {
            return (None, Tracked(None));
        }
        let tracked p = issued.tracked_unwrap().into_inner(view);
        let (frame, _token) = exchange(&self.frame, None, Tracked((p, view)));
        (frame, Tracked(Some(_token.get())))
    }

    #[inline(always)]
    pub(super) fn restore(&self, frame: T, Tracked(access): Tracked<Option<Access<T>>>)
        requires
            access.is_some(), self.holds(access.unwrap()),
            frame == self.original(),
    {
        proof { use_type_invariant(self); }
        let tracked (cell, view) = access.tracked_unwrap();
        let (_, Tracked(after)) = exchange(&self.frame, Some(frame), Tracked((cell, view)));
        let tracked (permission, seen) = after;
        let tracked (at, mut seen) = ViewAt::new_incl(permission, seen);
        let accepted;
        let tracked declined;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (held, last)) = inner;
            let ghost key = self.invariant@.constant();
            let ghost before = points.hist();
            let (result, Ghost(update)) = self.state.compare_exchange(
                HELD, READY, Ordering::SeqCst, Ordering::SeqCst,
                Tracked(&mut seen), Tracked(&mut points),
            );
            accepted = match result { Ok(_) => true, Err(_) => false };
            proof {
                if accepted {
                    let t = update.load_timestamp;
                    append(before, key.2, last@, t, READY, update.store_message_view);
                    assert(update.store_message_view.contains(permission.thread_view()));
                    declined = None;
                    inner = (points, (Some(at), Ghost(t + 1)));
                    assert(Protocol::inv(key, inner));
                } else {
                    declined = Some(at);
                    inner = (points, (held, last));
                }
            }
        });
        if !accepted {
            let tracked permission = declined.tracked_unwrap().into_inner(seen);
            let _dispose = exchange(&self.frame, None, Tracked((permission, seen)));
        }
    }
}

} // verus!

// SAFETY: a READY transition transfers exclusive access. A closed slot never transfers it again.
unsafe impl<T: Send> Sync for Slot<T> {}

#[verus_spec(slot =>
    ensures
        slot.1@.0.id() == slot.0.id(),
        slot.1@.0.value() == Some(frame),
        slot.1@.0.fraction() == 1real,
        slot.1@.0.thread_view() == slot.1@.1@,
)]
fn filled<T>(frame: T) -> (Owned<Option<T>>, Tracked<Access<T>>) {
    proof_decl! { let tracked initial; }
    let cell = {
        proof_with! { => Tracked(initial) }
        Owned::new(Some(frame))
    };
    (cell, verus_exec_expr! { Tracked(initial) })
}

#[inline(always)]
#[verus_spec(result =>
    requires
        _access@.0.id() == cell.id(),
        _access@.0.fraction() == 1real,
        _access@.1@.contains(_access@.0.thread_view()),
    ensures
        result.0 == _access@.0.value(),
        result.1@.0.id() == cell.id(),
        result.1@.0.value() == value,
        result.1@.0.fraction() == 1real,
        result.1@.0.thread_view() == result.1@.1@,
)]
fn exchange<T>(
    cell: &Owned<Option<T>>,
    value: Option<T>,
    _access: Tracked<Access<T>>,
) -> (Option<T>, Tracked<Access<T>>) {
    proof_decl! {
        let tracked (permission, view) = _access.get();
        let tracked updated;
    }
    // SAFETY: this caller holds the full permission acquired from READY.
    let old = unsafe {
        proof_with! { Tracked(permission), Tracked(view) => Tracked(updated) }
        cell.write(verus_exec_expr! {
            |slot: &mut Option<T>| -> (prior: Option<T>)
                ensures prior == *old(slot), *final(slot) == value,
            { core::mem::replace(slot, value) }
        })
    };
    (old, verus_exec_expr! { Tracked(updated) })
}
