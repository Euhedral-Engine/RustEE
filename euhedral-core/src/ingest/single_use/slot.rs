// verus: proven
//! The available state owns permission to take the original frame.

use super::cell::{Access, Permission, create, exchange};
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

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/ingest/single_use/dispatch.rs"]
mod clients;

verus! {

broadcast use group_view_history;

pub(super) const READY: u8 = 0;
const HELD: u8 = 1;
pub(super) const CLOSED: u8 = 2;
const WAITING: u8 = 3;  // CLOSED | HELD
const ARRIVED: u8 = 7;  // WAITING with one party finished

type Right = (GhostVarAuth<bool>, GhostVar<bool>);
type Held<T> = (Access<T>, Right);
type Outcome<N> = (N, Tracked<Option<Right>>, Ghost<Option<(u8, bool)>>, Ghost<Option<Transition>>);
type Closing = (bool, Ghost<Transition>, Tracked<Option<Right>>, Tracked<Option<Right>>);
type Transition = (AtomicHistory<u8>, nat);
type Claim<T> = (Option<T>, Tracked<Option<Held<T>>>, Ghost<Option<Transition>>, u8, Tracked<Option<Right>>);
type Key<T> = (CellId, Loc, nat, T, Loc, Loc);
type State<T> = (AtomicPointsTo<u8>, (Option<(ViewAt<Permission<T>>, Right)>, (Ghost<nat>, Option<Right>)));
struct Protocol;

spec fn contiguous(h: AtomicHistory<u8>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

spec fn sealed(h: AtomicHistory<u8>, last: nat) -> bool {
    forall|t: nat| #[trigger] h.contains_timestamp(t) ==> {
        &&& h.value(t) >= CLOSED ==> h.value(last) >= CLOSED
        &&& h.value(t) == ARRIVED ==> h.value(last) == ARRIVED
    }
}

spec fn issued(id: Loc, right: Right) -> bool {
    &&& right.0.id() == id
    &&& right.1.id() == id
    &&& !right.0@
    &&& !right.1@
}

impl<T> InvariantPredicate<Key<T>, State<T>> for Protocol {
    closed spec fn inv(k: Key<T>, s: State<T>) -> bool {
        let h = s.0.hist();
        let t = s.1.1.0@;
        let notification = s.1.1.1;
        &&& s.0.loc() == k.0
        &&& contiguous(h, k.2, t)
        &&& sealed(h, t)
        &&& notification.is_some() == (h.value(t) < CLOSED)
        &&& notification matches Some(right) ==> issued(k.5, right)
        &&& s.1.0.is_some() == (h.value(t) == READY)
        &&& s.1.0 matches Some((at, right)) ==> {
            let p = at.value();
            &&& issued(k.4, right)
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
        h.value(read) >= CLOSED ==> v >= CLOSED,
        h.value(read) == ARRIVED ==> v == ARRIVED,
        h.contains_timestamp(read),
        !h.contains_timestamp(read + 1),
    ensures
        read == last,
        contiguous(h.insert(read + 1, v, m), first, read + 1),
        sealed(h.insert(read + 1, v, m), read + 1),
{
    let next = h.insert(read + 1, v, m);
    assert(last == read);
    assert forall|t: nat| #[trigger] next.contains_timestamp(t) implies {
        &&& next.value(t) >= CLOSED ==> next.value(read + 1) >= CLOSED
        &&& next.value(t) == ARRIVED ==> next.value(read + 1) == ARRIVED
    } by {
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
        let (cell, Tracked(access)) = create(Some(frame));
        let tracked (permission, seen) = access;
        let tracked (at, seen) = ViewAt::new_incl(permission, seen);
        let (state, Tracked(points), Tracked(initial), Ghost(first)) =
            PAtomicWeakU8::new_incl(READY, Tracked(seen));
        let tracked right = GhostVarAuth::new(false);
        let tracked notification = GhostVarAuth::new(false);
        let ghost key = (state.loc(), cell.id(), first, frame, right.0.id(), notification.0.id());
        let tracked contents = (points, (Some((at, right)), (Ghost(first), Some(notification))));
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

    pub(super) closed spec fn owns(&self, right: Right) -> bool {
        issued(self.invariant@.constant().4, right)
    }

    pub(super) closed spec fn notifies(&self, right: Right) -> bool {
        issued(self.invariant@.constant().5, right)
    }

    proof fn exclude_two_uses(&self, tracked first: Right, tracked second: &Right)
        requires
            (self.owns(first) && self.owns(*second)) || (self.notifies(first) && self.notifies(*second)),
        ensures false,
    {
        let tracked (mut auth, mut right) = first;
        auth.update(&mut right, true);
        auth.agree(&second.1);
    }

    closed spec fn holds(&self, held: Held<T>) -> bool {
        let (token, right) = held;
        &&& self.owns(right)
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
        callbacks: (impl FnOnce(), impl FnOnce(T, bool), impl Fn()),
    ) -> (out: Outcome<u64>)
        requires
            demand > 0 ==> callbacks.1.requires((self.original(), true)),
            demand > 0 ==> test.requires((self.original(),)),
            forall|f: T, stop: bool| #[trigger] test.ensures((self.original(),), (f, stop)) ==> f == self.original(),
            demand > 0 ==> deliver.requires((self.original(),)),
            demand > 0 ==> callbacks.0.requires(()),
            demand > 0 ==> callbacks.1.requires((self.original(), false)),
            demand > 0 ==> callbacks.2.requires(()),
        ensures
            out.3@.is_some() == (out.0 == 1 || (out.2@ == Some((READY, true)) && out.1@.is_none())),
            out.3@ matches Some((h, time)) ==> out.0 == 0 ==> h.get_value(time) == Some(READY),
            out.0 <= 1, out.0 <= demand,
            out.3@ matches Some((h, time)) ==> out.0 == 1 ==> Self::observed(true, h, time)
                && !Self::reserved(h, time)
                && (h.value((time - 1) as nat) < CLOSED ==> callbacks.0.ensures((), ())),
            out.2@.is_none() == (demand == 0),
            out.0 == 1 <==> out.2@ == Some((READY, false)),
            out.2@ matches Some((prior, stopped)) ==> {
                &&& prior == READY ==> test.ensures((self.original(),), (self.original(), stopped))
                &&& prior != READY ==> out.1@.is_none()
            },
            out.0 == 1 ==> out.1@.is_some() && deliver.ensures((self.original(),), ()),
            out.1@ matches Some(right) ==> self.owns(right)
                && (out.0 == 0 ==> out.2@ == Some((READY, true)) && callbacks.1.ensures((self.original(), true), ())),
    {
        if demand == 0 {
            return (0, Tracked(None), Ghost(None), Ghost(None));
        }
        let (held, access, _, _prior, _) = self.take(false);
        if held.is_none() {
            return (0, Tracked(None), Ghost(Some((_prior, false))), Ghost(None));
        }
        let (frame, stopped) = test(held.unwrap());
        if stopped {
            let (released, restored) = self.restore(frame, access, callbacks.1);
            return (0, released, Ghost(Some((_prior, true))), restored);
        }
        deliver(frame);
        let (_, Ghost(closed), Tracked(other), _) = self.complete(true, callbacks);
        let tracked right = access.get().tracked_unwrap().1;
        proof {
            if other.is_some() {
                self.exclude_two_uses(other.tracked_unwrap(), &right);
            }
        }
        (1, Tracked(Some(right)), Ghost(Some((_prior, false))), Ghost(Some(closed)))
    }

    #[inline(always)]
    pub(super) fn request<R>(
        &self,
        demand: u64,
        receiver: impl FnOnce() -> Option<R>,
        send: impl FnOnce(R, T),
        callbacks: (impl FnOnce(), impl FnOnce(T, bool), impl Fn()),
    ) -> (out: Outcome<bool>)
        requires
            demand > 0 ==> receiver.requires(()),
            demand > 0 ==> callbacks.0.requires(()),
            demand > 0 ==> callbacks.1.requires((self.original(), false)),
            demand > 0 ==> callbacks.2.requires(()),
            forall|r: R| #[trigger] receiver.ensures((), Some(r)) ==> send.requires((r, self.original())),
        ensures
            out.3@.is_some() == out.0,
            out.0 == out.1@.is_some(),
            out.3@ matches Some((h, time)) ==> Self::observed(true, h, time)
                && !Self::reserved(h, time)
                && (h.value((time - 1) as nat) < CLOSED ==> callbacks.0.ensures((), ())),
            out.2@.is_none() == (demand == 0),
            out.0 == (out.2@ == Some((READY, true))),
            out.2@ matches Some((prior, attached)) ==> {
                &&& !attached ==> receiver.ensures((), None)
                &&& attached ==> exists|r: R| #[trigger] receiver.ensures((), Some(r))
            },
            out.1@ matches Some(right) ==> self.owns(right),
            out.0 ==> exists|r: R| receiver.ensures((), Some(r)) && #[trigger] send.ensures((r, self.original()), ()),
    {
        if demand == 0 {
            return (false, Tracked(None), Ghost(None), Ghost(None));
        }
        let target = receiver();
        if target.is_none() {
            return (false, Tracked(None), Ghost(Some((READY, false))), Ghost(None));
        }
        proof { assert(receiver.ensures((), Some(target.unwrap()))); }
        let (held, Tracked(access), _, _prior, _) = self.take(false);
        if held.is_none() {
            return (false, Tracked(None), Ghost(Some((_prior, true))), Ghost(None));
        }
        send(target.unwrap(), held.unwrap());
        let (_, Ghost(closed), Tracked(other), _) = self.complete(true, callbacks);
        let tracked right = access.tracked_unwrap().1;
        proof {
            if other.is_some() {
                self.exclude_two_uses(other.tracked_unwrap(), &right);
            }
        }
        (true, Tracked(Some(right)), Ghost(Some((_prior, true))), Ghost(Some(closed)))
    }

    // The release attempt precedes notification even when it returns a panic payload.
    #[inline(always)]
    pub(super) fn dispose<D>(
        frame: T, held: bool,
        release: impl FnOnce(T) -> D,
        finish: impl FnOnce(),
        fire: impl FnOnce(),
        resume: impl FnOnce(D),
    ) -> (receipt: Ghost<D>)
        requires
            release.requires((frame,)),
            held ==> finish.requires(()),
            !held ==> fire.requires(()),
            forall|d: D| #[trigger] release.ensures((frame,), d) ==> resume.requires((d,)),
        ensures
            release.ensures((frame,), receipt@),
            held ==> finish.ensures((), ()),
            !held ==> fire.ensures((), ()),
            resume.ensures((receipt@,), ()),
    {
        let dropped = release(frame);
        if held {
            finish();
        } else {
            fire();
        }
        resume(dropped);
        Ghost(dropped)
    }

    #[inline(always)]
    pub(super) fn complete(
        &self, held: bool, callbacks: (impl FnOnce(), impl FnOnce(T, bool), impl Fn()),
    ) -> (result: Closing)
        requires
            callbacks.0.requires(()),
            callbacks.1.requires((self.original(), false)),
            callbacks.2.requires(()),
        ensures
            Self::closes(result.0, result.1@.0, result.1@.1),
            result.0 == result.3@.is_some(),
            result.3@ matches Some(right) ==> self.notifies(right),
            result.0 ==> callbacks.0.ensures((), ()),
            Self::reserved(result.1@.0, result.1@.1) == result.2@.is_some(),
            result.2@ matches Some(right) ==> result.0 && self.owns(right)
                && callbacks.1.ensures((self.original(), false), ()),
    {
        let (notify, dispose, fire) = callbacks;
        let result = self.close(notify, dispose, || { fire(); });
        if held {
            self.arrive(fire);
        }
        result
    }

    pub(super) closed spec fn observed(closed: bool, history: AtomicHistory<u8>, time: nat) -> bool {
        &&& history.contains_timestamp(time)
        &&& closed == (history.value(time) >= CLOSED)
    }

    #[inline(always)]
    pub(super) fn is_closed(&self) -> (result: (bool, Ghost<Transition>))
        ensures Self::observed(result.0, result.1@.0, result.1@.1),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let ghost transition;
        let closed;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let (value, Ghost(read)) = self.state.load(
                Ordering::Acquire, Tracked(&mut view), Tracked(&inner.0),
            );
            closed = value >= CLOSED;
            proof {
                let history = inner.0.hist();
                assert(read.order == Ordering::Acquire);
                assert(view@.contains(read.message_view));
                assert(history.get(read.timestamp) == Some((value, read.message_view)));
                assert(closed ==> history.value(inner.1.1.0@) >= CLOSED);
                transition = (history, read.timestamp);
            }
        });
        (closed, Ghost(transition))
    }

    pub(super) closed spec fn closes(first: bool, history: AtomicHistory<u8>, time: nat) -> bool {
        &&& time > 0
        &&& history.contains_timestamp(time)
        &&& history.value(time) >= CLOSED
        &&& history.contains_timestamp((time - 1) as nat)
        &&& first == (history.value((time - 1) as nat) < CLOSED)
        &&& first ==> forall|t: nat| t < time && #[trigger] history.contains_timestamp(t)
            ==> history.value(t) < CLOSED
    }

    pub(super) closed spec fn reserved(history: AtomicHistory<u8>, time: nat) -> bool {
        history.value((time - 1) as nat) == READY
    }

    #[inline(always)]
    pub(super) fn close(
        &self,
        notify: impl FnOnce(),
        dispose: impl FnOnce(T, bool),
        fire: impl FnOnce(),
    ) -> (result: Closing)
        requires
            notify.requires(()),
            dispose.requires((self.original(), false)),
            fire.requires(()),
        ensures
            Self::closes(result.0, result.1@.0, result.1@.1),
            result.0 == result.3@.is_some(),
            result.3@ matches Some(right) ==> self.notifies(right),
            result.0 ==> notify.ensures((), ()),
            Self::reserved(result.1@.0, result.1@.1) == result.2@.is_some(),
            result.2@ matches Some(right) ==> result.0 && self.owns(right) && dispose.ensures((self.original(), false), ()),
    {
        let (untaken, Tracked(access), Ghost(transition), prior, notice) = self.take(true);
        proof {
            let (history, time) = transition.unwrap();
            assert(history.value(time) >= CLOSED);
        }
        if prior >= CLOSED {
            return (false, Ghost(transition.unwrap()), Tracked(None), notice);
        }
        notify();
        if prior == READY {
            dispose(untaken.unwrap(), false);
            return (true, Ghost(transition.unwrap()), Tracked(Some(access.tracked_unwrap().1)), notice);
        } else {
            self.arrive(fire);
        }
        (true, Ghost(transition.unwrap()), Tracked(None), notice)
    }

    // The receiver notification and the holder's release can finish in either order.
    #[inline(always)]
    fn arrive(&self, fire: impl FnOnce()) -> (second: bool)
        requires fire.requires(()),
        ensures second ==> fire.ensures((), ()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let ready;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (permission, (last, notification))) = inner;
            let ghost key = self.invariant@.constant();
            let ghost before = points.hist();
            let (read, Ghost(update)) = self.state.compare_exchange(
                WAITING, ARRIVED, Ordering::SeqCst, Ordering::SeqCst,
                Tracked(&mut view), Tracked(&mut points),
            );
            match read {
                Ok(_) => {
                    ready = false;
                    proof {
                        let t = update.load_timestamp;
                        append(before, key.2, last@, t, ARRIVED, update.store_message_view);
                        inner = (points, (permission, (Ghost(t + 1), notification)));
                        assert(Protocol::inv(key, inner));
                    }
                }
                Err(value) => {
                    ready = value == ARRIVED;
                    proof {
                        assert(before.get_value(update.load_timestamp) == Some(value));
                        assert(ready ==> before.value(last@) == ARRIVED);
                        inner = (points, (permission, (last, notification)));
                    }
                }
            }
        });
        if ready {
            fire();
        }
        ready
    }

    #[inline(always)]
    fn take(&self, close: bool) -> (result: Claim<T>)
        ensures
            result.4@.is_some() == (close && result.3 < CLOSED),
            result.4@ matches Some(right) ==> self.notifies(right),
            result.0.is_some() == result.1@.is_some(),
            result.0.is_some() == (result.3 == READY),
            result.2@.is_some() == (close || result.0.is_some()),
            result.2@ matches Some((h, t)) ==> {
                &&& t > 0
                &&& h.contains_timestamp(t)
                &&& h.contains_timestamp((t - 1) as nat)
                &&& h.get_value(t) == Some(if close { result.3 | CLOSED } else { HELD })
                &&& close ==> h.value(t) >= CLOSED
                &&& close && result.3 < CLOSED ==> forall|i: nat| i < t && #[trigger] h.contains_timestamp(i)
                    ==> h.value(i) < CLOSED
                &&& result.3 == h.value((t - 1) as nat)
                &&& sealed(h, t)
                &&& result.0.is_some() == (h.get_value((t - 1) as nat) == Some(READY))
            },
            result.0 matches Some(frame) ==> frame == self.original() && self.holds(result.1@.unwrap()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let ghost mut transition = None;
        let tracked issued;
        let tracked notice;
        let prior;
        if close {
            open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
                let tracked (mut points, (permission, (last, notification))) = inner;
                let ghost key = self.invariant@.constant();
                let ghost before = points.hist();
                let (read, Ghost(update)) = self.state.fetch_or(
                    CLOSED, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut points),
                );
                prior = read;
                proof {
                    let t = update.load_timestamp;
                    assert((prior | CLOSED) >= CLOSED) by (bit_vector);
                    assert(prior == ARRIVED ==> (prior | CLOSED) == ARRIVED) by (bit_vector);
                    assert(prior == HELD ==> (prior | CLOSED) == WAITING) by (bit_vector);
                    append(before, key.2, last@, t, prior | CLOSED, update.store_message_view);
                    assert(before.get(t) == Some((prior, update.load_message_view)));
                    assert(before.value(t) == prior);
                    assert(view@.contains(update.load_message_view));
                    if prior == READY {
                        assert(permission.is_some());
                        assert(view@.contains(permission.unwrap().0.value().thread_view()));
                    }
                    assert forall|i: nat| prior < CLOSED && i < t + 1
                        && #[trigger] points.hist().contains_timestamp(i) implies points.hist().value(i) < CLOSED by {
                        assert(before.contains_timestamp(i));
                    }
                    transition = Some((points.hist(), t + 1));
                    issued = permission;
                    notice = notification;
                    inner = (points, (None, (Ghost(t + 1), None)));
                    assert(Protocol::inv(key, inner));
                }
            });
        } else {
            proof { notice = None; }
            open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
                let tracked (mut points, (permission, (last, notification))) = inner;
                let ghost key = self.invariant@.constant();
                let ghost before = points.hist();
                let (read, Ghost(update)) = self.state.compare_exchange(
                    READY, HELD, Ordering::SeqCst, Ordering::SeqCst,
                    Tracked(&mut view), Tracked(&mut points),
                );
                match read {
                    Ok(value) => {
                        prior = value;
                        proof {
                            let t = update.load_timestamp;
                            append(before, key.2, last@, t, HELD, update.store_message_view);
                            assert(before.get(t) == Some((prior, update.load_message_view)));
                            assert(before.value(t) == prior);
                            assert(view@.contains(update.load_message_view));
                            if prior == READY {
                                assert(permission.is_some());
                                assert(view@.contains(permission.unwrap().0.value().thread_view()));
                            }
                            transition = Some((points.hist(), t + 1));
                            issued = permission;
                            inner = (points, (None, (Ghost(t + 1), notification)));
                            assert(Protocol::inv(key, inner));
                        }
                    }
                    Err(value) => {
                        prior = value;
                        proof {
                            issued = None;
                            inner = (points, (permission, (last, notification)));
                        }
                    }
                }
            });
        }
        if prior != READY {
            return (None, Tracked(None), Ghost(transition), prior, Tracked(notice));
        }
        let tracked (at, right) = issued.tracked_unwrap();
        let tracked p = at.into_inner(view);
        let (frame, _token) = exchange(&self.frame, None, Tracked((p, view)));
        (frame, Tracked(Some((_token.get(), right))), Ghost(transition), prior, Tracked(notice))
    }

    #[inline(always)]
    fn restore(
        &self, frame: T, Tracked(access): Tracked<Option<Held<T>>>, dispose: impl FnOnce(T, bool),
    )
        -> (out: (Tracked<Option<Right>>, Ghost<Option<Transition>>))
        requires
            dispose.requires((self.original(), true)),
            access.is_some(), self.holds(access.unwrap()),
            frame == self.original(),
        ensures
            out.0@.is_some() == out.1@.is_none(),
            out.1@ matches Some((h, t)) ==> h.get_value(t) == Some(READY),
            out.0@ matches Some(right) ==> self.owns(right) && dispose.ensures((frame, true), ()),
    {
        proof { use_type_invariant(self); }
        let tracked ((cell, view), right) = access.tracked_unwrap();
        let (_, Tracked(after)) = exchange(&self.frame, Some(frame), Tracked((cell, view)));
        let tracked (permission, seen) = after;
        let tracked (at, mut seen) = ViewAt::new_incl(permission, seen);
        let result;
        let tracked declined;
        let ghost mut restored = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => inner => {
            let tracked (mut points, (held, (last, notification))) = inner;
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
                    restored = Some((points.hist(), t + 1));
                    inner = (points, (Some((at, right)), (Ghost(t + 1), notification)));
                    assert(Protocol::inv(key, inner));
                } else {
                    declined = Some((at, right));
                    inner = (points, (held, (last, notification)));
                }
            }
        });
        if result.is_err() {
            let tracked (at, receipt) = declined.tracked_unwrap();
            let tracked permission = at.into_inner(seen);
            let (frame, _) = exchange(&self.frame, None, Tracked((permission, seen)));
            dispose(frame.unwrap(), true);
            return (Tracked(Some(receipt)), Ghost(None));
        }
        (Tracked(None), Ghost(restored))
    }
}

} // verus!

// SAFETY: a READY transition transfers exclusive access. A closed slot never transfers it again.
unsafe impl<T: Send> Sync for Slot<T> {}
