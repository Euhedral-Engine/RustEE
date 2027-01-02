// verus: proven
//! The first set owns the transition right.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
#[cfg(verus_keep_ghost)]
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::frac::FractionRA;
use vstd::thread::IsThread;

verus! {

broadcast use group_view_history;

pub(crate) type Right = Resource<FractionRA>;
pub(crate) type Notification = (bool, Tracked<Option<Right>>, Ghost<Option<(Event, Event)>>);
type Set = (bool, Tracked<Option<Right>>, Ghost<Event>, Tracked<IsThread>, Ghost<Event>);
type CloseStart = (bool, Tracked<Option<Right>>, Ghost<Option<(Event, Event)>>, Tracked<Option<IsThread>>);
type Key = (CellId, nat, Loc);
type State = (AtomicPointsTo<bool>, (Option<Right>, Ghost<Option<Event>>));
struct FlagState;

impl InvariantPredicate<Key, State> for FlagState {
    closed spec fn inv(key: Key, state: State) -> bool {
        let history = state.0.hist();
        &&& state.0.loc() == key.0
        &&& history.get_value(key.1) == Some(false)
        &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) ==> t == key.1
        &&& state.1.0.is_some() == state.1.1@.is_none()
        &&& state.1.1@ matches Some(winner) ==> winner.occurred()
            && winner.kind() == (EventKind::Write { location: key.0, timestamp: key.1 + 1, seq_cst: true })
        &&& state.1.0.is_some() == !history.contains_timestamp(key.1 + 1)
        &&& state.1.0 matches Some(right) ==> right.loc() == key.2 && right.value() == FractionRA::Frac(1real)
            && forall|t: nat| #[trigger] history.contains_timestamp(t) ==> t == key.1
    }
}

/// A load performed by this flag's sampling path.
#[allow(dead_code, reason = "closure observations erase from native Rust")]
pub(crate) tracked struct FlagSample {
    ghost location: CellId,
    ghost load: LoadData,
}

impl FlagSample {
    pub(crate) closed spec fn location(&self) -> CellId { self.location }
    pub(crate) closed spec fn load(&self) -> LoadData { self.load }
}

pub(crate) struct EdgeFlag {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased flag history and transition right")]
    invariant: Tracked<ObjectiveInvariant<Key, State, FlagState>>,
}

impl EdgeFlag {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.atomic.loc() == self.invariant@.constant().0
    }

    pub(crate) closed spec fn location(&self) -> CellId {
        self.invariant@.constant().0
    }

    pub(crate) closed spec fn initial(&self) -> nat {
        self.invariant@.constant().1
    }

    pub(crate) closed spec fn transition(&self) -> Loc {
        self.invariant@.constant().2
    }

    pub(crate) open spec fn authorizes(&self, right: Right) -> bool {
        right.loc() == self.transition() && right.value() == FractionRA::Frac(1real)
    }

    pub(crate) proof fn excludes_duplicate(&self, tracked mut first: Right, tracked second: &Right)
        requires self.authorizes(first), self.authorizes(*second),
        ensures false,
    {
        first.validate_2(second);
        assert(FractionRA::op(first.value(), second.value()) == FractionRA::Invalid);
    }

    pub(crate) fn new() -> (flag: Self) {
        let (atomic, Tracked(point), Tracked(initial_view), Ghost(first)) =
            PAtomicWeakBool::new(false);
        let tracked right = Resource::alloc(FractionRA::Frac(1real));
        let ghost key = (atomic.loc(), first, right.loc());
        proof {
            let history = point.hist();
            assert(history.get(first) == Some((false, initial_view@)));
            assert forall|t: nat| #[trigger] history.contains_timestamp(t)
                implies t == first by {
                assert(history.get(t).is_some());
            }
            assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
                implies t == first by {
                assert(history.contains_timestamp(t));
            }
            assert(FlagState::inv(key, (point, (Some(right), Ghost(None)))));
        }
        let tracked invariant = ObjectiveInvariant::new(key, (point, (Some(right), Ghost(None))), 0);
        Self { atomic, invariant: Tracked(invariant) }
    }

    #[inline]
    pub(crate) fn sample(&self, order: Ordering) -> (out: (bool, Tracked<FlagSample>))
        requires order == Ordering::Acquire || order == Ordering::Relaxed || order == Ordering::SeqCst,
        ensures out.1@.location() == self.location(),
            out.1@.load().order == order, out.0 == (out.1@.load().timestamp != self.initial()),
    {
        proof { use_type_invariant(self); }
        let ghost initial = self.initial();
        let tracked mut view = ViewSeen::new();
        let value;
        let tracked receipt;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (seen, Ghost(load)) = self.atomic.load(order, Tracked(&mut view), Tracked(&state.0));
            value = seen;
            proof {
                receipt = FlagSample { location: self.location(), load };
                assert(state.0.hist().get_value(load.timestamp) == Some(seen));
                assert(state.0.hist().get_value(initial) == Some(false));
            }
        });
        (value, Tracked(receipt))
    }

    #[inline]
    pub(crate) fn load(&self, order: Ordering) -> bool
        requires order == Ordering::Acquire || order == Ordering::Relaxed || order == Ordering::SeqCst,
    {
        self.sample(order).0
    }

    #[inline]
    fn set_recorded(
        &self, local: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: Set)
        ensures
            out.0 == out.1@.is_some(),
            out.1@ matches Some(right) ==> self.authorizes(right),
            records(*old(local), *final(local), out.3@, out.2@),
            self.attempt((out.2@, out.4@), out.0),
            out.2@.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == self.invariant@.constant().0 && seq_cst
                && (out.0 == (timestamp == self.invariant@.constant().1 + 1)),
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let taken;
        let ghost swap;
        let ghost winner;
        let tracked site;
        let tracked mut right = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let (previous, Ghost(update), Ghost(event), Tracked(thread)) =
                self.atomic.swap_sc_event(true, local, Tracked(view), Tracked(&mut state.0));
            taken = !previous;
            proof {
                swap = event;
                site = thread;
                let after = state.0.hist();
                let read = update.load_timestamp;
                assert(before.get_value(read) == Some(previous));
                assert(after == before.insert(read + 1, true, update.store_message_view));
                if !previous {
                    assert(read == key.1);
                    assert(!before.contains_timestamp(key.1 + 1));
                    right = state.1.0;
                    state.1 = (None, Ghost(Some(event)));
                } else {
                    assert(read != key.1);
                    assert(!state.1.0.is_some());
                }
                assert forall|t: nat| #[trigger] after.get_value(t) == Some(false)
                    implies t == key.1 by {
                    assert(t != read + 1);
                    assert(before.get_value(t) == Some(false));
                }
                winner = state.1.1@.unwrap();
                assert(FlagState::inv(key, state));
            }
        });
        (taken, Tracked(right), Ghost(swap), Tracked(site), Ghost(winner))
    }

    pub(crate) open spec fn attempt(&self, events: (Event, Event), won: bool) -> bool {
        let (swap, winner) = events;
        &&& winner.occurred()
        &&& winner.kind() == (EventKind::Write {
            location: self.location(), timestamp: self.initial() + 1, seq_cst: true,
        })
        &&& swap.occurred()
        &&& swap.kind() matches EventKind::Write { location, timestamp, seq_cst }
            && location == self.location() && seq_cst && (won == (timestamp == self.initial() + 1))
        &&& won == (swap == winner)
    }

    #[inline]
    pub(crate) fn notify<T>(&self, receiver: Option<T>, callback: impl FnOnce(T))
        -> (out: Notification)
        requires receiver matches Some(target) ==> callback.requires((target,)),
        ensures
            out.0 == out.1@.is_some(),
            out.1@ matches Some(right) ==> self.authorizes(right),
            out.2@.is_some() == receiver.is_some(),
            out.2@ matches Some(events) ==> self.attempt(events, out.0),
            out.0 ==> (receiver matches Some(target) && callback.ensures((target,), ())),
    {
        let Some(target) = receiver else {
            return (false, Tracked(None), Ghost(None));
        };
        let mut local = LocalOrder::begin();
        let tracked mut view = ViewSeen::new();
        let (won, right, Ghost(swap), _, Ghost(winner)) = self.set_recorded(&mut local, Tracked(&mut view));
        if won {
            callback(target);
        }
        (won, right, Ghost(Some((swap, winner))))
    }

    #[inline]
    pub(crate) fn begin_close(&self, local: &mut LocalOrder)
        -> (out: CloseStart)
        ensures
            out.0 == out.1@.is_some(),
            out.0 == out.2@.is_some(),
            out.0 == out.3@.is_some(),
            out.1@ matches Some(right) ==> self.authorizes(right),
            out.2@ matches Some((swap, fence)) ==> swap.occurred() && fence.occurred()
                && swap.execution() == execution() && fence.execution() == execution()
                && swap.kind() == (EventKind::Write {
                    location: self.location(),
                    timestamp: self.initial() + 1,
                    seq_cst: true,
                })
                && fence.kind() == EventKind::Fence && sequenced_before(swap, fence)
                && fence.thread() == out.3@.unwrap()@ && final(local).last() == Some(fence),
    {
        let tracked mut view = ViewSeen::new();
        let (won, right, Ghost(swap), Tracked(set_thread), _) =
            self.set_recorded(local, Tracked(&mut view));
        if !won {
            return (false, right, Ghost(None), Tracked(None));
        }
        let (Ghost(fence), Tracked(fence_thread)) = fence_sc(local, Tracked(&mut view));
        proof { set_thread.agrees(fence_thread); }
        (true, right, Ghost(Some((swap, fence))), Tracked(Some(fence_thread)))
    }
    #[inline]
    pub(crate) fn load_sc(&self, local: &mut LocalOrder)
        -> (out: (bool, Ghost<Event>, Tracked<IsThread>))
        ensures
            records(*old(local), *final(local), out.2@, out.1@),
            out.1@.is_sc_load(),
            out.1@.kind() matches EventKind::Load { location, source }
                && location == self.location() && (out.0 == (source != self.initial())),
    {
        proof { use_type_invariant(self); }
        let ghost initial = self.initial();
        let tracked mut view = ViewSeen::new();
        let value;
        let ghost receipt;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (seen, Ghost(load), Ghost(event), Tracked(id)) =
                self.atomic.load_sc_event(local, Tracked(&mut view), Tracked(&state.0));
            value = seen;
            proof {
                receipt = event;
                thread = id;
                assert(state.0.hist().get_value(load.timestamp) == Some(seen));
                assert(state.0.hist().get_value(initial) == Some(false));
            }
        });
        (value, Ghost(receipt), Tracked(thread))
    }

}

} // verus!
