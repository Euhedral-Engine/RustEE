// verus: proven
//! A queue holder takes a pending drain with one read-modify-write.

use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::ReleaseOwner;
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

broadcast use group_view_history;

struct Pending;

impl InvariantPredicate<AtomicPointsTo<bool>, AtomicPointsTo<bool>> for Pending {
    open spec fn inv(initial: AtomicPointsTo<bool>, point: AtomicPointsTo<bool>) -> bool {
        point.loc() == initial.loc()
    }
}

pub(super) struct DrainSignal {
    flag: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased access to the flag history")]
    invariant: Tracked<ObjectiveInvariant<AtomicPointsTo<bool>, AtomicPointsTo<bool>, Pending>>,
}

pub(super) type Read = (Event, nat, bool, AtomicHistory<bool>);
pub(super) type Poll = (Read, Option<Event>);
pub(super) type Exchange = (bool, Ghost<(Event, UpdateData, AtomicHistory<bool>)>, Tracked<IsThread>);
pub(super) type Start<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<(Option<Event>, Poll)>);
pub(super) type Retry<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<(Event, Event, Poll)>);
pub(super) type Prior = (Ghost<Event>, IsThread);

impl DrainSignal {
    pub(super) closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.invariant@.constant().get_timestamp(view)
    }

    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.invariant@.constant().loc() == self.flag.loc()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.flag.loc()
    }

    #[inline]
    pub(super) fn new() -> Self {
        let (flag, Tracked(points), _, _) = PAtomicWeakBool::new(false);
        let tracked invariant = ObjectiveInvariant::<_, _, Pending>::new(points, points, 0);
        DrainSignal { flag, invariant: Tracked(invariant) }
    }

    #[inline]
    pub(super) fn observe(
        &self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((value, read, thread): (bool, Ghost<Read>, Tracked<IsThread>))
        ensures
            read@.0.kind() == (EventKind::Load { location: self.loc(), source: read@.1 }),
            self.timestamp(old(view)@) matches Some(time) ==> time <= read@.1,
            read@.2 == value,
            read@.3.get_value(read@.1) == Some(value),
            records(*old(order), *final(order), thread@, read@.0),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let value;
        let ghost receipt;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().inner() => point => {
            let (pending, Ghost(load), Ghost(event), Tracked(id)) =
                self.flag.load_sc_event(order, Tracked(view), Tracked(&point));
            value = pending;
            proof {
                receipt = (event, load.timestamp, pending, point.hist());
                thread = id;
            }
        });
        (value, Ghost(receipt), Tracked(thread))
    }

    #[inline]
    pub(super) fn exchange(
        &self, value: bool,
    ) -> ((previous, change, thread): Exchange)
        ensures
            change@.0.occurred(), change@.0.execution() == execution(),
            change@.0.kind() == (EventKind::Write {
                location: self.loc(), timestamp: change@.1.load_timestamp + 1, seq_cst: true,
            }),
            change@.2.get_value(change@.1.load_timestamp) == Some(previous),
            change@.2.get_value(change@.1.load_timestamp + 1) == Some(value),
            change@.1.store_message_view.contains_strict(change@.1.load_message_view),
    {
        proof { use_type_invariant(self); }
        let previous;
        let mut order = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        let ghost receipt;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().inner() => point => {
            let (prior, Ghost(update), Ghost(event), Tracked(id)) =
                self.flag.swap_sc_event(value, &mut order, Tracked(&mut view), Tracked(&mut point));
            previous = prior;
            proof {
                receipt = (event, update, point.hist());
                thread = id;
            }
        });
        (previous, Ghost(receipt), Tracked(thread))
    }

    #[inline]
    pub(super) fn post(
        &self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((event, thread): (Ghost<Event>, Tracked<IsThread>))
        ensures
            records(*old(order), *final(order), thread@, event@),
            event@.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == self.loc() && seq_cst
                && self.timestamp(final(view)@).is_some()
                && timestamp <= self.timestamp(final(view)@).unwrap(),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let ghost receipt;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().inner() => point => {
            let (_, Ghost(event), Tracked(id)) = self.flag.store_event(
                true, Ordering::SeqCst, order, Tracked(view), Tracked(&mut point),
            );
            proof { receipt = event; thread = id; }
        });
        (Ghost(receipt), Tracked(thread))
    }

    pub(super) open spec fn observed<'a, T>(
        &self, slot: &ClaimCell<T>, prior: Option<Event>, next: Option<ClaimGuard<'a, T>>, poll: Poll,
    ) -> bool {
        let (read, attempt) = poll;
        &&& read.0.occurred() && read.0.execution() == execution()
        &&& read.0.kind() == (EventKind::Load { location: self.loc(), source: read.1 })
        &&& read.3.get_value(read.1) == Some(read.2)
        &&& attempt.is_some() == read.2
        &&& prior.is_some() ==> sequenced_before(prior.unwrap(), read.0)
        &&& next.is_some() ==> read.2 && next.unwrap().active()
            && next.unwrap().cell() == slot && slot.valid(*next.unwrap().payload_value())
        &&& attempt matches Some(event) ==> {
            &&& event.occurred() && event.execution() == execution()
            &&& sequenced_before(read.0, event)
            &&& prior.is_some() ==> sequenced_before(prior.unwrap(), event)
            &&& next.is_none() ==> (event.kind() matches EventKind::FailedCas { location, .. }
                && location == slot.location())
        }
    }

    #[inline]
    fn poll<'a, T, A: FnOnce()>(
        &self, slot: &'a ClaimCell<T>, prepare: impl FnOnce() -> A, order: &mut LocalOrder,
        Tracked(prior): Tracked<Option<Prior>>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((next, poll): (Option<ClaimGuard<'a, T>>, Ghost<Poll>))
        requires
            slot.wf(), slot.shared_access(),
            prior matches Some((event, thread)) ==> old(order).last() == Some(event@)
                && event@.thread() == thread@,
            prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
        ensures
            self.timestamp(old(view)@) matches Some(time) ==> time <= poll@.0.1,
            self.observed(slot, if prior.is_some() { Some(prior.unwrap().0@) } else { None }, next, poll@),
    {
        let (pending, Ghost(read), Tracked(reader)) = self.observe(order, Tracked(view));
        proof {
            if prior.is_some() {
                prior.tracked_unwrap().1.agrees(reader);
            }
        }
        if !pending {
            return (None, Ghost((read, None)));
        }
        let after = prepare();
        let (guard, Ghost(attempt), Tracked(contender), _) =
            slot.try_claim_event(order, Tracked(view));
        proof {
            reader.agrees(contender);
            if prior.is_some() {
                sequenced_before_transitive(prior.unwrap().0@, read.0, attempt);
            }
        }
        if guard.is_some() { after(); }
        (guard, Ghost((read, Some(attempt))))
    }

    #[inline]
    pub(super) fn start<'a, T, A: FnOnce()>(
        &self, slot: &'a ClaimCell<T>, post: bool, prepare: impl FnOnce() -> A,
    ) -> ((next, evidence): Start<'a, T>)
        requires
            slot.wf(), slot.shared_access(),
            prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
        ensures
            self.observed(slot, evidence@.0, next, evidence@.1),
            evidence@.0.is_some() == post,
            evidence@.0 matches Some(event) ==> event.occurred() && event.execution() == execution()
                && (event.kind() matches EventKind::Write { location, timestamp, seq_cst }
                    && location == self.loc() && seq_cst && timestamp <= evidence@.1.0.1),
    {
        let mut order = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        let tracked mut prior = None;
        let ghost mut written = None;
        if post {
            let (_event, Tracked(id)) = self.post(&mut order, Tracked(&mut view));
            proof { prior = Some((_event, id)); written = Some(_event@); }
        }
        let (guard, Ghost(poll)) = self.poll(slot, prepare, &mut order, Tracked(prior), Tracked(&mut view));
        (guard, Ghost((written, poll)))
    }

    #[inline]
    pub(super) fn retry<'a, T, A: FnOnce()>(
        &self, slot: &'a ClaimCell<T>, held: ClaimGuard<'a, T>, released: impl FnOnce(), prepare: impl FnOnce() -> A,
    ) -> ((next, evidence): Retry<'a, T>)
        requires
            released.requires(()), prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
            slot.wf(), slot.shared_access(), held.active(), held.cell() == slot,
            slot.valid(*held.payload_value()),
            slot.valid_release(*held.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            released.ensures((), ()),
            self.observed(slot, Some(evidence@.1), next, evidence@.2),
            evidence@.0.occurred(), evidence@.1.occurred(),
            evidence@.0.execution() == execution(), evidence@.1.execution() == execution(),
            evidence@.1.kind() == EventKind::Fence,
            sequenced_before(evidence@.0, evidence@.1),
            evidence@.0.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == slot.location() && held.claim_timestamp() < timestamp && !seq_cst,
    {
        let mut order = LocalOrder::begin();
        let (Ghost(unlock), _fence, Tracked(id), Tracked(mut view), _) =
            held.release_seq_cst_event(&mut order);
        released();
        let (guard, Ghost(poll)) = self.poll(slot, prepare, &mut order,
            Tracked(Some((_fence, id))), Tracked(&mut view));
        (guard, Ghost((unlock, _fence@, poll)))
    }

}

}
