// verus: proven

use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::hot_source_word::{COMPLETE_ADDRESS, Refusal, State, classify, state_from};
#[cfg(verus_keep_ghost)]
use super::source_history::{advance, lifecycle};
#[cfg(not(verus_keep_ghost))]
use super::word::{Refusal, State, classify};
#[cfg(not(verus_keep_ghost))]
use crate::frames::box_owner::BoxOwner;
#[cfg(verus_keep_ghost)]
use crate::verus::box_owner::BoxOwner;

verus! {

broadcast use group_view_history;

type Held<T> = Option<ViewAt<BoxOwner<T>>>;
type History<T> = (AtomicPointsTo<*mut T>, (Ghost<nat>, Held<T>));
type Invariant<T> = ObjectiveInvariant<(CellId, nat), History<T>, SlotInvariant>;
type Published<T> = Option<(*mut T, ThreadView)>;
type Observation<T> = Ghost<(AtomicPointsTo<*mut T>, LoadData, ThreadView, nat, Published<T>)>;
type Removal<T> = Ghost<(AtomicPointsTo<*mut T>, AtomicPointsTo<*mut T>, UpdateData, ThreadView, nat)>;
type Reclamation<T> = (Tracked<Option<BoxOwner<T>>>, Ghost<Option<*mut T>>);

spec fn publication<T>(held: Held<T>) -> Published<T> {
    match held {
        Some(owner) => Some((owner.value().ptr(), owner.thread_view())),
        None => None,
    }
}

struct SlotInvariant;

impl<T> InvariantPredicate<(CellId, nat), History<T>> for SlotInvariant {
    closed spec fn inv(key: (CellId, nat), state: History<T>) -> bool {
        let history = state.0.hist();
        let published = history.get_value(key.1 + 1);
        &&& state.0.loc() == key.0
        &&& lifecycle(state.0, key.1, state.1.0@)
        &&& state.1.1.is_some() == (published matches Some(link) && state_from(link) is Attached)
        &&& state.1.1 matches Some(held) ==> {
            &&& held.value().is_init()
            &&& published == Some(held.value().ptr())
            &&& history.thread_view(state.1.0@).contains(held.thread_view())
            &&& history.thread_view(key.1 + 1).contains(held.thread_view())
        }
    }
}

#[verifier::accept_recursive_types(T)]
pub(super) struct Slot<T> {
    word: PAtomicWeakPtr<T>,
    #[allow(dead_code, reason = "erased source history")]
    inv: Tracked<Option<Invariant<T>>>,
}

impl<T> Slot<T> {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.inv@ matches Some(inv) ==> inv.constant().0 == self.word.loc()
    }

    pub(super) closed spec fn location(&self) -> CellId { self.word.loc() }

    pub(super) closed spec fn ready(&self) -> bool {
        self.inv@.is_some()
    }

    pub(super) fn new() -> (slot: Self)
        ensures slot.ready(),
    {
        let (word, Tracked(point), _, Ghost(first)) = PAtomicWeakPtr::new(ptr::null_mut());
        let tracked inv = ObjectiveInvariant::new((word.loc(), first), (point, (Ghost(first), None)), 0);
        Self { word, inv: Tracked(Some(inv)) }
    }

    #[inline]
    pub(super) fn observe(&self) -> ((value, receipt): (*mut T, Observation<T>))
        requires self.ready(),
        ensures
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(receipt@.1.timestamp) == Some(value),
            receipt@.1.order == Ordering::Acquire,
            receipt@.2.contains(receipt@.1.message_view),
            state_from(value) is Attached ==> {
                &&& receipt@.1.timestamp == receipt@.3 + 1
                &&& receipt@.4 matches Some((link, ready))
                    && link == value && receipt@.2.contains(ready)
            },
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let result;
        let tracked inv = self.inv.borrow().tracked_borrow();
        open_atomic_invariant!(inv.inner() => state => {
            let (value, Ghost(read)) = self.word.load(Ordering::Acquire, Tracked(&mut view), Tracked(&state.0));
            let ghost published = publication(state.1.1);
            proof {
                if state_from(value) is Attached {
                    let ready = published.unwrap().1;
                    ThreadView::contains_trans(view@, read.message_view, ready);
                }
            }
            result = (value, Ghost((state.0, read, view@, inv.constant().1, published)));
        });
        result
    }

    #[inline]
    fn attach_owned(
        &self, link: *mut T, Tracked(owner): Tracked<BoxOwner<T>>,
    ) -> ((outcome, rejected): (Result<(), Refusal>, Tracked<Option<BoxOwner<T>>>))
        requires self.ready(), state_from(link) is Attached, owner.is_init(), owner.ptr() == link,
        ensures rejected@ == if outcome.is_ok() { None } else { Some(owner) },
    {
        let (first, _) = self.observe();
        match classify(first) {
            State::Attached(_) => return (Err(Refusal::AlreadyAttached), Tracked(Some(owner))),
            State::Complete => return (Err(Refusal::Complete), Tracked(Some(owner))),
            State::Empty => {},
        }
        let (result, rejected) = self.publish(first, link, Tracked(owner));
        let outcome = match result {
            Ok(_) => Ok(()),
            Err(previous) => match classify(previous) {
                State::Attached(_) => Err(Refusal::AlreadyAttached),
                State::Complete => Err(Refusal::Complete),
                State::Empty => unreachable!(),
            },
        };
        (outcome, rejected)
    }

    #[inline]
    fn publish(
        &self,
        empty: *mut T,
        link: *mut T,
        Tracked(owner): Tracked<BoxOwner<T>>,
    ) -> ((result, rejected): (Result<*mut T, *mut T>, Tracked<Option<BoxOwner<T>>>))
        requires
            self.ready(),
            empty.addr() == 0,
            state_from(link) is Attached,
            owner.is_init(),
            owner.ptr() == link,
        ensures
            rejected@ == if result.is_ok() { None } else { Some(owner) },
            result matches Err(previous) ==> previous.addr() != 0,
    {
        proof { use_type_invariant(self); }
        let tracked (held, mut view) = ViewAt::new(owner);
        let mut order = LocalOrder::begin();
        let outcome;
        let tracked rejected;
        let tracked inv = self.inv.borrow().tracked_borrow();
        open_atomic_invariant!(inv.inner() => state => {
            let ghost prior = state.0;
            let ghost before = view@;
            let (result, Ghost(update), _, _) = self.word.compare_exchange_sc_event(
                empty, link, &mut order, Tracked(&mut view), Tracked(&mut state.0),
            );
            outcome = result;
            proof {
                if let Ok(previous) = result {
                    advance(prior, state.0, inv.constant().1, state.1.0@, before, view@, previous, link, update);
                    state.1.0 = Ghost(update.load_timestamp + 1);
                    assert(update.store_message_view.contains(held.thread_view()));
                    state.1.1 = Some(held);
                    rejected = None;
                } else {
                    rejected = Some(held.into_inner(view));
                }
            }
        });
        (outcome, Tracked(rejected))
    }

    #[inline]
    pub(super) fn close(&self, closed: *mut T) -> ((previous, receipt): (*mut T, Removal<T>))
        requires self.ready(), closed.addr() == COMPLETE_ADDRESS,
        ensures
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp),
            receipt@.0.hist().get_value(receipt@.2.load_timestamp) == Some(previous),
            receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1),
            receipt@.2.success_order == Ordering::SeqCst,
            receipt@.3.contains(receipt@.2.load_message_view),
            state_from(previous) is Attached ==> receipt@.2.load_timestamp == receipt@.4 + 1,
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let result;
        let tracked inv = self.inv.borrow().tracked_borrow();
        open_atomic_invariant!(inv.inner() => state => {
            let ghost prior = state.0;
            let ghost before = view@;
            let (previous, Ghost(update)) =
                self.word.swap(closed, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut state.0));
            proof {
                let first = inv.constant().1;
                let tip = state.1.0@;
                advance(prior, state.0, first, tip, before, view@, previous, closed, update);
                if state.1.1.is_some() {
                    let ghost held = state.1.1.unwrap();
                    ThreadView::contains_trans(update.store_message_view, update.load_message_view, held.thread_view());
                    assert(prior.hist().get(first + 1) == state.0.hist().get(first + 1));
                }
                state.1.0 = Ghost(update.load_timestamp + 1);
            }
            result = (previous, Ghost((prior, state.0, update, view@, inv.constant().1)));
        });
        result
    }

    pub(super) fn take_for_drop(&mut self) -> ((last, reclaimed): (*mut T, Reclamation<T>))
        requires old(self).ready(),
        ensures
            !final(self).ready(),
            reclaimed.0@.is_some() == reclaimed.1@.is_some(),
            reclaimed.0@ matches Some(owner) ==> owner.is_init() && Some(owner.ptr()) == reclaimed.1@,
            state_from(last) is Attached ==> reclaimed.1@ == Some(last),
            state_from(last) is Empty ==> reclaimed.1@.is_none(),
    {
        proof { use_type_invariant(&*self); }
        let ghost first = self.inv@.unwrap().constant().1;
        let tracked state = self.inv.borrow_mut().tracked_take().into_inner();
        let (last, Tracked(seen)) = self.word.read_for_drop(Tracked(state.0), Ghost(state.1.0@));
        let tracked mut owner = None;
        let ghost installed = match publication(state.1.1) {
            Some((link, _)) => Some(link),
            None => None,
        };
        proof {
            let history = state.0.hist();
            let tip = state.1.0@;
            assert(history.get(tip).is_some());
            if state_from(last) is Attached {
                assert(tip == first + 1);
                assert(history.get_value(first + 1) == Some(last));
            }
            if state_from(last) is Empty {
                assert(tip == first);
                assert(history.get_value(first + 1).is_none());
            }
            if state.1.1.is_some() {
                owner = Some(state.1.1.tracked_unwrap().into_inner(seen));
            }
        }
        (last, (Tracked(owner), Ghost(installed)))
    }
}

} // verus!

#[verus_verify]
impl<T> Slot<T> {
    #[inline]
    #[verus_spec(outcome =>
        with Tracked(owner): Tracked<BoxOwner<T>> -> rejected: Tracked<Option<BoxOwner<T>>>
        requires
            self.ready(),
            state_from(link) is Attached,
            owner.is_init(),
            owner.ptr() == link,
        ensures
            rejected@ == if outcome.is_ok() { None } else { Some(owner) },
    )]
    pub(super) fn attach(&self, link: *mut T) -> Result<(), Refusal> {
        let (result, _rejected) = verus_exec_expr! { self.attach_owned(link, Tracked(owner)) };
        proof_with! { |= _rejected }
        result
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Default for Slot<T> {
    fn default() -> Self {
        Self::new()
    }
}
