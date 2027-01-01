// verus: proven
//! The downstream slot moves its inline payload permission from empty to published.

use super::edge_flag::{EdgeFlag, FlagSample, Notification};
use core::marker::PhantomData;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PCell;
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::thread::IsThread;

#[path = "edge_slot/borrow.rs"]
mod borrow;
use borrow::{Borrow, borrow_published};
#[cfg(verus_keep_ghost)]
#[path = "verus/edge_order.rs"]
mod order;
#[path = "verus/edge_publication.rs"]
mod publication;
#[cfg(verus_keep_ghost)]
pub(crate) use order::paired_notification;
#[cfg(verus_keep_ghost)]
use publication::Seal;
pub(crate) use publication::Stamp;
#[cfg(verus_keep_ghost)]
pub(crate) use publication::agree as agree_publication;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(crate) const EMPTY: u8 = 0;
pub(crate) const INSTALLING: u8 = 1;
pub(crate) const READY: u8 = 2;

#[allow(dead_code, reason = "installer phases are erased from native code")]
pub(crate) ghost enum Phase {
    Empty,
    Installing(ThreadView),
    Ready(StoreData),
}

type Install = GhostVar<Phase>;
type Key = (CellId, nat, Loc, CellId, AtomicPointsTo<u8>, Loc);
type State<T> = (AtomicPointsTo<u8>, (Option<Install>, (GhostVarAuth<Phase>, (Option<ViewAt<PointsTo<T>>>, Stamp<T>))));
type Ticket<T> = Option<(Install, PointsTo<T>, ViewSeen)>;
type Publication<T> = (Ghost<StoreData>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<Stamp<T>>);
pub(crate) type AttachTrace = (Event, Event);
pub(crate) type CloseTrace = (Event, Event, Event);
type AttachNotification<T> = (Result<(), T>, Ghost<Option<(AttachTrace, bool)>>, Notification, Tracked<Option<Stamp<T>>>);
type RecordedRead<'a, T> = (Option<&'a T>, Ghost<Event>, Tracked<IsThread>, Ghost<Option<(StoreData, T)>>, Tracked<Option<Stamp<T>>>);
type AcquiredTarget<'a, T> = (Option<&'a T>, Ghost<Option<(StoreData, T)>>, Tracked<Option<Stamp<T>>>);
type LiveTarget<'a, T> = (Option<&'a T>, Tracked<FlagSample>, Ghost<Option<(StoreData, T)>>, Ghost<Option<Event>>, Tracked<Option<Stamp<T>>>);
type Handoff<'a, T> = (Ghost<Option<&'a T>>, Tracked<FlagSample>, Ghost<Option<(StoreData, T)>>, Ghost<Option<Event>>, Tracked<Option<Stamp<T>>>);
type Attachment<'a, T> = (Result<Option<&'a T>, T>, Ghost<Option<AttachTrace>>, Tracked<Option<Stamp<T>>>);
type Closing<'a, T> = (bool, Option<&'a T>, Ghost<Option<CloseTrace>>, Tracked<Option<Stamp<T>>>);
type CloseNotification<T> = (bool, Ghost<Option<(CloseTrace, bool)>>, Notification, Tracked<Option<Stamp<T>>>);
type Observation<T> = (u8, Ghost<LoadData>, Ghost<Event>, Tracked<IsThread>, Tracked<Option<Borrow<T>>>, Tracked<Option<Stamp<T>>>);
struct TagState;

impl<T> InvariantPredicate<Key, State<T>> for TagState {
    closed spec fn inv(key: Key, state: State<T>) -> bool {
        let history = state.0.hist();
        &&& state.0.loc() == key.0
        &&& key.4.loc() == key.0
        &&& state.1.1.1.1.loc() == key.5
        &&& state.1.1.1.1.value() == match state.1.1.0@ {
            Phase::Ready(write) => Seal::Published(write, state.1.1.1.0.unwrap().value().value()),
            _ => Seal::Empty,
        }
        &&& history.get_value(key.1) == Some(EMPTY)
        &&& state.1.0.is_some() == !history.contains_timestamp(key.1 + 1)
        &&& state.1.1.0.id() == key.2
        &&& state.1.0.is_some() == (state.1.1.0@ is Empty)
        &&& state.1.0 matches Some(install) ==> install.id() == key.2
            && install@ is Empty
        &&& state.1.0.is_none() ==> history.get_value(key.1 + 1) == Some(INSTALLING)
        &&& state.1.1.1.0.is_none() == (state.1.1.0@ is Installing)
        &&& state.1.1.0@ matches Phase::Installing(view) ==> {
            &&& state.0.get_timestamp(view).is_some()
            &&& state.0.get_timestamp(view).unwrap() >= key.1 + 1
        }
        &&& state.1.1.1.0 matches Some(payload) ==> payload.value().id() == key.3
            && match state.1.1.0@ {
                Phase::Empty => payload.value().is_uninit()
                    && history.thread_view(key.1).contains(payload.thread_view()),
                Phase::Ready(write) => payload.value().is_init()
                    && write.message_view.contains(payload.thread_view()),
                Phase::Installing(_) => false,
            }
        &&& state.1.1.0@ matches Phase::Ready(write) ==> write.order == Ordering::SeqCst
            && write.timestamp > key.1 + 1
            && history.get(write.timestamp) == Some((READY, write.message_view))
        &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> {
            ||| t == key.1
            ||| !state.1.0.is_some() && t == key.1 + 1
            ||| state.1.1.0@ matches Phase::Ready(write) && t == write.timestamp
        }
    }
}

#[verifier::reject_recursive_types(T)]
pub(crate) struct EdgeSlot<T> {
    atomic: PAtomicWeakU8,
    payload: PCell<T>,
    ownership: PhantomData<T>,
    #[allow(dead_code, reason = "erased tag history and installation permission")]
    invariant: Tracked<ObjectiveInvariant<Key, State<T>, TagState>>,
}

impl<T> EdgeSlot<T> {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        &&& self.atomic.loc() == self.invariant@.constant().0
        &&& self.payload.id() == self.invariant@.constant().3
    }

    pub(crate) closed spec fn location(&self) -> CellId {
        self.invariant@.constant().0
    }

    pub(crate) closed spec fn publication(&self) -> Loc { self.invariant@.constant().5 }

    pub(crate) closed spec fn installing_stamp(&self) -> nat {
        self.invariant@.constant().1 + 1
    }

    closed spec fn stamp(&self, view: ThreadView) -> Option<nat> {
        self.invariant@.constant().4.get_timestamp(view)
    }

    pub(crate) closed spec fn installer(&self) -> Loc {
        self.invariant@.constant().2
    }

    pub(crate) fn new() -> (tag: Self) {
        let (payload, Tracked(vacant)) = PCell::empty();
        let tracked (vacant, seen) = ViewAt::new(vacant);
        let (atomic, Tracked(point), Tracked(view), Ghost(first)) =
            PAtomicWeakU8::new_incl(EMPTY, Tracked(seen));
        let tracked (authority, install) = GhostVarAuth::new(Phase::Empty);
        let tracked stamp = Stamp::<T>::alloc(Seal::Empty);
        let ghost key = (atomic.loc(), first, install.id(), payload.id(), point, stamp.loc());
        proof {
            let history = point.hist();
            assert(history.get(first) == Some((EMPTY, view@)));
            assert forall|t: nat| #[trigger] history.contains_timestamp(t)
                implies t == first by {
                assert(history.get(t).is_some());
            }
            assert(TagState::inv(key, (point, (Some(install), (authority, (Some(vacant), stamp))))));
        }
        let tracked invariant = ObjectiveInvariant::new(key, (point, (Some(install), (authority, (Some(vacant), stamp)))), 0);
        Self { atomic, payload, ownership: PhantomData, invariant: Tracked(invariant) }
    }

    #[inline]
    #[allow(clippy::redundant_pattern_matching, reason = "Verus rejects is_ok inside an open atomic invariant")]
    fn claim(&self) -> (out: (bool, Tracked<Ticket<T>>))
        ensures
            out.0 == out.1@.is_some(),
            out.1@ matches Some((install, vacant, seen)) ==> install.id() == self.installer()
                && install@ == Phase::Installing(seen@) && vacant.id() == self.payload.id() && vacant.is_uninit(),
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let tracked mut view = ViewSeen::new();
        let won;
        let tracked mut install = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let (result, Ghost(update)) = self.atomic.compare_exchange(
                EMPTY, INSTALLING, Ordering::Acquire, Ordering::Acquire,
                Tracked(&mut view), Tracked(&mut state.0),
            );
            won = matches!(result, Ok(_));
            proof {
                if won {
                    assert(before.get_value(update.load_timestamp) == Some(EMPTY));
                    assert(update.load_timestamp == key.1);
                    assert(!before.contains_timestamp(key.1 + 1));
                    let after = state.0.hist();
                    assert(after == before.insert(key.1 + 1, INSTALLING, update.store_message_view));
                    let tracked mut right = state.1.0.tracked_unwrap();
                    state.1.0 = None;
                    state.1.1.0.update(&mut right, Phase::Installing(view@));
                    let tracked payload = state.1.1.1.0.tracked_take();
                    let tracked vacant = payload.into_inner(view);
                    install = Some((right, vacant, view));
                    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                        implies t == key.1 || t == key.1 + 1 by {
                        if t != key.1 + 1 {
                            assert(before.contains_timestamp(t));
                        }
                    }
                }
                assert(TagState::inv(key, state));
            }
        });
        (won, Tracked(install))
    }

    #[inline]
    fn publish(&self, value: T, local: &mut LocalOrder, Tracked(ticket): Tracked<Ticket<T>>)
        -> (receipt: Publication<T>)
        requires ticket matches Some((install, vacant, seen)) && install.id() == self.installer()
            && install@ == Phase::Installing(seen@) && vacant.id() == self.payload.id() && vacant.is_uninit(),
        ensures
            receipt.4@.loc() == self.publication(),
            receipt.4@.value() == Seal::Published(receipt.0@, value),
            receipt.0@.order == Ordering::SeqCst,
            receipt.0@.timestamp > self.installing_stamp(),
            self.stamp(receipt.3@@).is_some(),
            self.stamp(receipt.3@@).unwrap() >= receipt.0@.timestamp,
            receipt.1@.kind() == (EventKind::Write {
                location: self.location(), timestamp: receipt.0@.timestamp, seq_cst: true,
            }),
            records(*old(local), *final(local), receipt.2@, receipt.1@),
    {
        proof { use_type_invariant(self); }
        let tracked (mut install, mut vacant, seen) = ticket.tracked_unwrap();
        self.payload.put(Tracked(&mut vacant), value);
        let tracked (payload, mut view) = ViewAt::new_incl(vacant, seen);
        let ghost key = self.invariant@.constant();
        let ghost write_receipt;
        let ghost event_receipt;
        let tracked thread_receipt;
        let tracked published;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            proof {
                state.1.1.0.agree(&install);
                assert(state.1.1.0@ == Phase::Installing(seen@));
                state.0.get_timestamp_monotonic(view@, seen@);
            }
            let (Ghost(write), Ghost(event), Tracked(thread)) =
                self.atomic.store_sc_event(READY, local, Tracked(&mut view), Tracked(&mut state.0));
            proof {
                write_receipt = write;
                event_receipt = event;
                thread_receipt = thread;
                state.1.1.1.0 = Some(payload);
                publication::publish(&mut state.1.1.1.1, write, value);
                published = publication::copy(&state.1.1.1.1);
                state.1.1.0.update(&mut install, Phase::Ready(write));
                let after = state.0.hist();
                assert(after == before.insert(write.timestamp, READY, write.message_view));
                state.0.get_timestamp_loc(key.4, view@);
                assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                    implies t == key.1 || t == key.1 + 1 || t == write.timestamp by {
                    if t != write.timestamp {
                        assert(before.contains_timestamp(t));
                    }
                }
                assert(TagState::inv(key, state));
            }
        });
        (Ghost(write_receipt), Ghost(event_receipt), Tracked(thread_receipt), Tracked(view), Tracked(published))
    }

    #[inline]
    fn load(&self, local: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> (out: Observation<T>)
        ensures
            out.0 == EMPTY || out.0 == INSTALLING || out.0 == READY,
            out.1@.order == Ordering::Acquire,
            out.2@.kind() == (EventKind::Load { location: self.location(), source: out.1@.timestamp }),
            (out.1@.timestamp > self.installing_stamp()) == (out.0 == READY),
            self.stamp(old(view)@).is_some() ==> out.1@.timestamp >= self.stamp(old(view)@).unwrap(),
            records(*old(local), *final(local), out.3@, out.2@),
            (out.0 == READY) == out.4@.is_some(),
            out.4@.is_some() == out.5@.is_some(),
            out.5@ matches Some(stamp) ==> stamp.loc() == self.publication()
                && stamp.value() == Seal::Published(out.4@.unwrap().publication(), out.4@.unwrap().value()),
            out.4@ matches Some(borrow) ==> borrow.cell() == self.payload.id()
                && borrow.publication().order == Ordering::SeqCst
                && borrow.publication().timestamp == out.1@.timestamp
                && borrow.publication().message_view == out.1@.message_view,
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let ghost prior = view@;
        let value;
        let ghost receipt;
        let ghost event_receipt;
        let tracked thread_receipt;
        let tracked permission;
        let tracked stamp;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (tag, Ghost(load), Ghost(event), Tracked(thread)) =
                self.atomic.load_acquire_event(local, Tracked(view), Tracked(&state.0));
            value = tag;
            proof {
                state.0.get_timestamp_loc(key.4, prior);
                receipt = load;
                event_receipt = event;
                thread_receipt = thread;
                assert(state.0.hist().get_value(load.timestamp) == Some(value));
                assert(state.0.hist().contains_timestamp(load.timestamp));
                stamp = if value == READY { Some(publication::copy(&state.1.1.1.1)) } else { None };
                permission = if value == READY {
                    let tracked payload = state.1.1.1.0.tracked_borrow();
                    let write = match state.1.1.0@ {
                        Phase::Ready(write) => write,
                        _ => arbitrary(),
                    };
                    Some(Borrow::acquire(payload, *view, write))
                } else {
                    None
                };
            }
        });
        (value, Ghost(receipt), Ghost(event_receipt), Tracked(thread_receipt), Tracked(permission), Tracked(stamp))
    }

    #[inline]
    fn get_recorded(&self, local: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> (out: RecordedRead<'_, T>)
        ensures
            out.0.is_some() == out.3@.is_some(),
            out.3@ matches Some((write, payload)) ==> *out.0.unwrap() == payload
                && write.order == Ordering::SeqCst
                && out.1@.kind() == (EventKind::Load { location: self.location(), source: write.timestamp }),
            out.3@.is_some() == out.4@.is_some(),
            out.4@ matches Some(stamp) ==> stamp.loc() == self.publication()
                && stamp.value() == Seal::Published(out.3@.unwrap().0, out.3@.unwrap().1),
            records(*old(local), *final(local), out.2@, out.1@),
            self.stamp(old(view)@).is_some() && self.stamp(old(view)@).unwrap() > self.installing_stamp()
                ==> out.0.is_some(),
            out.1@.kind() matches EventKind::Load { location, source }
                && location == self.location() && (out.0.is_some() == (source > self.installing_stamp())),
    {
        proof { use_type_invariant(self); }
        let (tag, _, event, thread, Tracked(permission), stamp) = self.load(local, Tracked(view));
        let ghost acquired = if permission.is_some() {
            Some((permission.unwrap().publication(), permission.unwrap().value()))
        } else {
            None
        };
        let value = if tag == READY {
            let tracked witness = permission.tracked_unwrap();
            Some(borrow_published(&self.payload, Tracked(witness)))
        } else {
            None
        };
        (value, event, thread, Ghost(acquired), stamp)
    }

    pub(crate) open spec fn stamp_matches(&self, stamp: Option<Stamp<T>>, receipt: Option<(StoreData, T)>) -> bool {
        &&& stamp.is_some() == receipt.is_some()
        &&& stamp matches Some(published) ==> published.loc() == self.publication()
            && published.value() == Seal::Published(receipt.unwrap().0, receipt.unwrap().1)
    }

    #[inline]
    pub(crate) fn get(&self) -> (out: AcquiredTarget<'_, T>)
        ensures out.0.is_some() == out.1@.is_some(),
            self.stamp_matches(out.2@, out.1@),
            out.1@ matches Some((write, payload)) ==> *out.0.unwrap() == payload
                && write.order == Ordering::SeqCst,
    {
        let mut local = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        let (value, _, _, receipt, stamp) = self.get_recorded(&mut local, Tracked(&mut view));
        (value, receipt, stamp)
    }

    pub(crate) open spec fn live_read(&self, closed: &EdgeFlag, sample: FlagSample,
        read: Option<Event>, publication: Option<(StoreData, T)>) -> bool
    {
        &&& sample.location() == closed.location()
        &&& sample.load().order == Ordering::Relaxed
        &&& read.is_some() == (sample.load().timestamp == closed.initial())
        &&& read matches Some(event) ==> event.occurred()
            && (event.kind() matches EventKind::Load { location, source }
                && location == self.location() && (publication.is_some() == (source > self.installing_stamp()))
                && (publication matches Some((write, _)) ==> source == write.timestamp))
        &&& publication.is_some() ==> read.is_some()
    }

    #[inline]
    pub(crate) fn live(&self, closed: &EdgeFlag)
        -> (out: LiveTarget<'_, T>)
        ensures self.live_read(closed, out.1@, out.3@, out.2@),
            self.stamp_matches(out.4@, out.2@),
            out.0.is_some() == out.2@.is_some(),
            out.2@ matches Some((write, payload)) ==> *out.0.unwrap() == payload
                && write.order == Ordering::SeqCst,
    {
        let (stopped, sample) = closed.sample(Ordering::Relaxed);
        if stopped {
            return (None, sample, Ghost(None), Ghost(None), Tracked(None));
        }
        let mut local = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        let (value, Ghost(read), _, receipt, stamp) =
            self.get_recorded(&mut local, Tracked(&mut view));
        (value, sample, receipt, Ghost(Some(read)), stamp)
    }

    #[inline(always)]
    pub(crate) fn send<F>(&self, closed: &EdgeFlag, frame: F, dispatch: impl FnOnce(&T, F))
        -> (out: Handoff<'_, T>)
        requires forall|target: &T| #[trigger] dispatch.requires((target, frame)),
        ensures self.live_read(closed, out.1@, out.3@, out.2@),
            self.stamp_matches(out.4@, out.2@),
            out.0@.is_some() == out.2@.is_some(),
            out.2@ matches Some((write, payload)) ==> out.1@.load().timestamp == closed.initial()
                && write.order == Ordering::SeqCst && *out.0@.unwrap() == payload
                && dispatch.ensures((out.0@.unwrap(), frame), ()),
    {
        let (target, sample, receipt, read, stamp) = self.live(closed);
        if let Some(target) = target {
            dispatch(target, frame);
        }
        (Ghost(target), sample, receipt, read, stamp)
    }

    pub(crate) open spec fn attach_trace(&self, closed: &EdgeFlag, trace: AttachTrace, observed: bool) -> bool {
        let (store, check) = trace;
        &&& store.occurred() && check.occurred()
        &&& store.execution() == execution() && check.execution() == execution()
        &&& sequenced_before(store, check) && check.is_sc_load()
        &&& store.kind() matches EventKind::Write { location, timestamp, seq_cst }
            && location == self.location() && seq_cst && timestamp > self.installing_stamp()
        &&& check.kind() matches EventKind::Load { location, source }
            && location == closed.location() && (observed == (source != closed.initial()))
    }

    pub(crate) open spec fn close_trace(&self, closed: &EdgeFlag, trace: CloseTrace, observed: bool) -> bool {
        let (swap, fence, read) = trace;
        &&& swap.occurred() && fence.occurred() && read.occurred()
        &&& swap.execution() == execution() && fence.execution() == execution() && read.execution() == execution()
        &&& swap.kind() == (EventKind::Write {
            location: closed.location(), timestamp: closed.initial() + 1, seq_cst: true,
        })
        &&& fence.kind() == EventKind::Fence && sequenced_before(swap, fence)
        &&& sequenced_before(fence, read)
        &&& read.kind() matches EventKind::Load { location, source }
            && location == self.location() && (observed == (source > self.installing_stamp()))
    }

    #[inline]
    fn install_receiver(&self, closed: &EdgeFlag, value: T)
        -> (out: Attachment<'_, T>)
        ensures
            match out.0 {
                Err(refused) => refused == value && out.1@.is_none() && out.2@.is_none(),
                Ok(target) => out.1@ matches Some(trace) && self.attach_trace(closed, trace, target.is_some())
                    && (out.2@ matches Some(stamp) && stamp.loc() == self.publication()
                        && (stamp.value() matches Seal::Published(_, payload) && payload == value))
                    && (target matches Some(reference) ==> *reference == value),
            },
    {
        let (claimed, ticket) = self.claim();
        if !claimed {
            return (Err(value), Ghost(None), Tracked(None));
        }
        let mut local = LocalOrder::begin();
        let (_, Ghost(store), Tracked(install_thread), Tracked(mut view), Tracked(sent)) =
            self.publish(value, &mut local, ticket);
        let (observed, Ghost(check), Tracked(check_thread)) = closed.load_sc(&mut local);
        proof { install_thread.agrees(check_thread); }
        let receiver = if observed {
            let (target, _, _, _, Tracked(acquired)) = self.get_recorded(&mut local, Tracked(&mut view));
            proof { publication::agree(&sent, acquired.tracked_borrow()); }
            target
        } else {
            None
        };
        (Ok(receiver), Ghost(Some((store, check))), Tracked(Some(sent)))
    }

    #[inline]
    fn close_and_get<'a>(&'a self, closed: &EdgeFlag)
        -> (out: Closing<'a, T>)
        ensures
            out.0 == out.2@.is_some(),
            out.1.is_some() == out.3@.is_some(),
            out.3@ matches Some(stamp) ==> stamp.loc() == self.publication()
                && (stamp.value() matches Seal::Published(_, payload) && payload == *out.1.unwrap()),
            out.2@ matches Some(trace) ==> self.close_trace(closed, trace, out.1.is_some()),
    {
        let mut local = LocalOrder::begin();
        let (won, _, Ghost(closure), Tracked(thread)) = closed.begin_close(&mut local);
        if !won {
            return (false, None, Ghost(None), Tracked(None));
        }
        let tracked mut view = ViewSeen::new();
        let (value, Ghost(read), Tracked(read_thread), _, stamp) =
            self.get_recorded(&mut local, Tracked(&mut view));
        proof { thread.tracked_unwrap().agrees(read_thread); }
        let ghost (swap, fence) = closure.unwrap();
        (true, value, Ghost(Some((swap, fence, read))), stamp)
    }


    #[inline]
    pub(crate) fn attach_and_notify<'a, R>(
        &'a self, closed: &EdgeFlag, told: &EdgeFlag, value: T,
        select: impl FnOnce(&'a T) -> Option<R>, callback: impl FnOnce(R),
    ) -> (out: AttachNotification<T>)
        requires
            forall|target: &'a T| #[trigger] select.requires((target,)),
            forall|target: &'a T, receiver: R| #[trigger] select.ensures((target,), Some(receiver))
                ==> callback.requires((receiver,)),
        ensures
            out.2.0 == out.2.1@.is_some(),
            out.2.1@ matches Some(right) ==> told.authorizes(right),
            out.2.2@ matches Some(events) ==> told.attempt(events, out.2.0),
            match out.0 {
                Err(refused) => refused == value && out.1@.is_none() && !out.2.0,
                Ok(()) => out.1@ matches Some((trace, observed)) && self.attach_trace(closed, trace, observed)
                    && (out.2.0 ==> observed)
                    && (out.3@ matches Some(stamp) && stamp.loc() == self.publication()
                        && (stamp.value() matches Seal::Published(_, payload) && payload == value))
                    && (observed && out.2.2@.is_none() ==> exists|target: &'a T|
                        *target == value && #[trigger] select.ensures((target,), None)),
            },
            out.2.0 ==> exists|target: &'a T, receiver: R|
                *target == value && #[trigger] select.ensures((target,), Some(receiver)) && callback.ensures((receiver,), ()),
    {
        let (installed, Ghost(trace), stamp) = self.install_receiver(closed, value);
        match installed {
            Err(refused) => (Err(refused), Ghost(None), (false, Tracked(None), Ghost(None)), stamp),
            Ok(candidate) => {
                let ghost observed = candidate.is_some();
                let receiver = match candidate {
                    Some(target) => select(target),
                    None => None,
                };
                let notification = told.notify(receiver, callback);
                (Ok(()), Ghost(Some((trace.unwrap(), observed))), notification, stamp)
            }
        }
    }

    #[inline]
    pub(crate) fn close_and_notify<'a, R>(
        &'a self, closed: &EdgeFlag, told: &EdgeFlag,
        select: impl FnOnce(&'a T) -> Option<R>, callback: impl FnOnce(R),
    ) -> (out: CloseNotification<T>)
        requires
            forall|target: &'a T| #[trigger] select.requires((target,)),
            forall|target: &'a T, receiver: R| #[trigger] select.ensures((target,), Some(receiver))
                ==> callback.requires((receiver,)),
        ensures
            out.0 == out.1@.is_some(),
            out.2.0 == out.2.1@.is_some(),
            out.2.1@ matches Some(right) ==> told.authorizes(right),
            out.2.2@ matches Some(events) ==> told.attempt(events, out.2.0),
            out.1@ matches Some((trace, observed)) ==> self.close_trace(closed, trace, observed)
                && (out.2.0 ==> observed)
                && observed == out.3@.is_some(),
            out.3@ matches Some(stamp) ==> stamp.loc() == self.publication() && stamp.value() is Published,
            out.3@ matches Some(stamp) ==> out.2.2@.is_none() ==> exists|target: &'a T|
                (stamp.value() matches Seal::Published(_, payload) && payload == *target)
                    && #[trigger] select.ensures((target,), None),
            out.2.0 ==> exists|target: &'a T, receiver: R|
                (out.3@.unwrap().value() matches Seal::Published(_, payload) && payload == *target)
                    && #[trigger] select.ensures((target,), Some(receiver)) && callback.ensures((receiver,), ()),
    {
        let (closed, candidate, Ghost(trace), stamp) = self.close_and_get(closed);
        let ghost observed = candidate.is_some();
        let receiver = match candidate {
            Some(target) => select(target),
            None => None,
        };
        let notification = told.notify(receiver, callback);
        let ghost receipt = match trace {
            Some(receipt) => Some((receipt, observed)),
            None => None,
        };
        (closed, Ghost(receipt), notification, stamp)
    }

    #[inline]
    pub(crate) fn try_install(&self, value: T) -> (out: Result<(), T>)
        ensures out matches Err(refused) ==> refused == value,
    {
        let (claimed, ticket) = self.claim();
        let mut local = LocalOrder::begin();
        if claimed {
            self.publish(value, &mut local, ticket);
            Ok(())
        } else {
            Err(value)
        }
    }

    #[inline]
    pub(crate) fn installing(&self) -> bool {
        let mut local = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        self.load(&mut local, Tracked(&mut view)).0 == INSTALLING
    }
}

/// Checks the final tag under exclusive access and consumes custody exactly once.
#[inline]
fn take_for_drop<T>(
    atomic: &mut PAtomicWeakU8, payload: &mut PCell<T>,
    Ghost(key): Ghost<Key>, Tracked(state): Tracked<State<T>>,
    Tracked(seen): Tracked<ViewSeen>,
) -> (removed: Option<T>)
    requires
        old(atomic).loc() == key.0,
        old(payload).id() == key.3,
        TagState::inv(key, state),
        !(state.1.1.0@ is Installing),
        state.1.1.0@ is Ready
            ==> seen@.contains(state.1.1.1.0.unwrap().thread_view()),
    ensures
        removed.is_some() == (state.1.1.0@ is Ready),
        state.1.1.0@ is Ready ==> removed == Some(state.1.1.1.0.unwrap().value().value()),
{
    let tracked (point, (_, (phase, (custody, _)))) = state;
    let ghost tip = match phase@ {
        Phase::Ready(write) => write.timestamp,
        _ => key.1,
    };
    proof {
        let history = point.hist();
        assert forall|t: nat| #[trigger] history.contains_timestamp(t) implies t <= tip by {}
    }
    let tag = atomic.word_for_drop(Tracked(point), Ghost(tip));
    if *tag == READY {
        let tracked mut cell = custody.tracked_unwrap().into_inner(seen);
        Some(payload.take(Tracked(&mut cell)))
    } else {
        None
    }
}


} // verus!

#[cfg(not(verus_keep_ghost))]
#[path = "edge_slot/teardown.rs"]
mod teardown;
