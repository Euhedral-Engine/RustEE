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
type Transition = (AtomicHistory<u8>, nat);
type Claim<T> = (Option<T>, Tracked<Option<Access<T>>>, Ghost<Option<Transition>>);
type Key<T> = (CellId, Loc, nat, T);
type State<T> = (AtomicPointsTo<u8>, (Option<ViewAt<Permission<T>>>, Ghost<nat>));
struct Protocol;

spec fn contiguous(h: AtomicHistory<u8>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

spec fn sealed(h: AtomicHistory<u8>, last: nat) -> bool {
    forall|t: nat| #[trigger] h.contains_timestamp(t) && h.value(t) == CLOSED
        ==> h.value(last) == CLOSED
}

impl<T> InvariantPredicate<Key<T>, State<T>> for Protocol {
    closed spec fn inv(k: Key<T>, s: State<T>) -> bool {
        let h = s.0.hist();
        let t = s.1.1@;
        &&& s.0.loc() == k.0
        &&& contiguous(h, k.2, t)
        &&& sealed(h, t)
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
        sealed(h, last),
        h.value(read) == CLOSED ==> v == CLOSED,
        h.contains_timestamp(read),
        !h.contains_timestamp(read + 1),
    ensures
        read == last,
        contiguous(h.insert(read + 1, v, m), first, read + 1),
        sealed(h.insert(read + 1, v, m), read + 1),
{
    let next = h.insert(read + 1, v, m);
    assert(last == read);
    assert forall|t: nat| #[trigger] next.contains_timestamp(t) && next.value(t) == CLOSED
        implies next.value(read + 1) == CLOSED by {
        if t != read + 1 {
            assert(h.contains_timestamp(t));
            assert(next.value(t) == h.value(t));
        }
    }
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

    /// Ownership stays with the stop guard until it returns the same frame.
    #[inline(always)]
    pub(super) fn pull(
        &self,
        demand: u64,
        test: impl FnOnce(T) -> (T, bool),
        deliver: impl FnOnce(T),
    ) -> (count: u64)
        requires
            demand > 0 ==> test.requires((self.original(),)),
            forall|f: T, stop: bool| #[trigger] test.ensures((self.original(),), (f, stop)) ==> f == self.original(),
            demand > 0 ==> deliver.requires((self.original(),)),
        ensures
            count <= 1, count <= demand,
            count == 1 ==> test.ensures((self.original(),), (self.original(), false)),
            count == 1 ==> deliver.ensures((self.original(),), ()),
    {
        if demand == 0 {
            return 0;
        }
        let (held, access, _) = self.take(false);
        match held {
            None => 0,
            Some(frame) => {
                let (frame, stopped) = test(frame);
                if stopped {
                    self.restore(frame, access);
                    return 0;
                }
                deliver(frame);
                1
            },
        }
    }

    #[inline(always)]
    pub(super) fn request<R>(
        &self,
        demand: u64,
        receiver: impl FnOnce() -> Option<R>,
        send: impl FnOnce(R, T),
    ) -> (sent: bool)
        requires
            demand > 0 ==> receiver.requires(()),
            forall|r: R| #[trigger] receiver.ensures((), Some(r)) ==> send.requires((r, self.original())),
        ensures
            sent ==> demand > 0,
            sent ==> exists|r: R| receiver.ensures((), Some(r)) && #[trigger] send.ensures((r, self.original()), ()),
    {
        if demand == 0 {
            return false;
        }
        match receiver() {
            None => false,
            Some(target) => match self.take(false).0 {
                None => false,
                Some(frame) => {
                    send(target, frame);
                    true
                },
            },
        }
    }

    #[inline(always)]
    pub(super) fn close(&self, notify: impl FnOnce(), release: impl FnOnce(Option<T>))
        requires
            notify.requires(()),
            release.requires((None,)),
            release.requires((Some(self.original()),)),
        ensures
            notify.ensures((), ()),
            release.ensures((None,), ()) || release.ensures((Some(self.original()),), ()),
    {
        let (untaken, _, Ghost(transition)) = self.take(true);
        proof {
            let (history, time) = transition.unwrap();
            assert(history.get_value(time) == Some(CLOSED));
        }
        notify();
        release(untaken);
    }

    #[inline(always)]
    fn take(&self, close: bool) -> (result: Claim<T>)
        ensures
            result.0.is_some() == result.1@.is_some(),
            result.2@.is_some() == (close || result.0.is_some()),
            result.2@ matches Some((h, t)) ==> {
                &&& t > 0
                &&& h.get_value(t) == Some(if close { CLOSED } else { HELD })
                &&& sealed(h, t)
                &&& result.0.is_some() == (h.get_value((t - 1) as nat) == Some(READY))
            },
            result.0 matches Some(frame) ==> frame == self.original() && self.holds(result.1@.unwrap()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let ghost mut transition = None;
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
                    append(before, key.2, last@, t, CLOSED, update.store_message_view);
                    assert(before.get(t) == Some((prior, update.load_message_view)));
                    assert(before.value(t) == prior);
                    assert(view@.contains(update.load_message_view));
                    if acquired {
                        assert(permission.is_some());
                        assert(view@.contains(permission.unwrap().value().thread_view()));
                    }
                    transition = Some((points.hist(), t + 1));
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
                            append(before, key.2, last@, t, HELD, update.store_message_view);
                            assert(before.get(t) == Some((prior, update.load_message_view)));
                            assert(before.value(t) == prior);
                            assert(view@.contains(update.load_message_view));
                            if acquired {
                                assert(permission.is_some());
                                assert(view@.contains(permission.unwrap().value().thread_view()));
                            }
                            transition = Some((points.hist(), t + 1));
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
            return (None, Tracked(None), Ghost(transition));
        }
        let tracked p = issued.tracked_unwrap().into_inner(view);
        let (frame, _token) = exchange(&self.frame, None, Tracked((p, view)));
        (frame, Tracked(Some(_token.get())), Ghost(transition))
    }

    #[inline(always)]
    fn restore(&self, frame: T, Tracked(access): Tracked<Option<Access<T>>>)
        requires
            access.is_some(), self.holds(access.unwrap()),
            frame == self.original(),
    {
        proof { use_type_invariant(self); }
        let tracked (cell, view) = access.tracked_unwrap();
        let (_, Tracked(after)) = exchange(&self.frame, Some(frame), Tracked((cell, view)));
        let tracked (permission, seen) = after;
        let tracked (at, mut seen) = ViewAt::new_incl(permission, seen);
        let result;
        let tracked declined;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (held, last)) = inner;
            let ghost key = self.invariant@.constant();
            let ghost before = points.hist();
            let (observed, Ghost(update)) = self.state.compare_exchange(
                HELD, READY, Ordering::SeqCst, Ordering::SeqCst,
                Tracked(&mut seen), Tracked(&mut points),
            );
            result = observed;
            proof {
                if result.is_ok() {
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
        if result.is_err() {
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
