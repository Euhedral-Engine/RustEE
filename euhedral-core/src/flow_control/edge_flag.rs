// verus: proven
//! The first set owns the transition right.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_view_history;

pub(crate) type Right = GhostVar<()>;
type Key = (CellId, nat, Loc);
type State = (AtomicPointsTo<bool>, Option<Right>);
struct FlagState;

impl InvariantPredicate<Key, State> for FlagState {
    closed spec fn inv(key: Key, state: State) -> bool {
        let history = state.0.hist();
        &&& state.0.loc() == key.0
        &&& history.get_value(key.1) == Some(false)
        &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) ==> t == key.1
        &&& state.1.is_some() == !history.contains_timestamp(key.1 + 1)
        &&& state.1 matches Some(right) ==> right.id() == key.2
            && forall|t: nat| #[trigger] history.contains_timestamp(t) ==> t == key.1
    }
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

    pub(crate) closed spec fn transition(&self) -> Loc {
        self.invariant@.constant().2
    }

    pub(crate) fn new() -> (flag: Self) {
        let (atomic, Tracked(point), Tracked(initial_view), Ghost(first)) =
            PAtomicWeakBool::new(false);
        let tracked (_, right) = GhostVarAuth::new(());
        let ghost key = (atomic.loc(), first, right.id());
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
            assert(FlagState::inv(key, (point, Some(right))));
        }
        let tracked invariant = ObjectiveInvariant::new(key, (point, Some(right)), 0);
        Self { atomic, invariant: Tracked(invariant) }
    }

    #[inline]
    pub(crate) fn load(&self, order: Ordering) -> bool
        requires order == Ordering::Acquire || order == Ordering::Relaxed || order == Ordering::SeqCst,
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let value;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            value = self.atomic.load(order, Tracked(&mut view), Tracked(&state.0)).0;
        });
        value
    }

    #[inline]
    pub(crate) fn set(&self) -> (out: (bool, Tracked<Option<Right>>))
        ensures
            out.0 == out.1@.is_some(),
            out.1@ matches Some(right) ==> right.id() == self.transition(),
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let tracked mut view = ViewSeen::new();
        let taken;
        let tracked mut right = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let (previous, Ghost(update)) =
                self.atomic.swap(true, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut state.0));
            taken = !previous;
            proof {
                let after = state.0.hist();
                let read = update.load_timestamp;
                assert(before.get_value(read) == Some(previous));
                assert(after == before.insert(read + 1, true, update.store_message_view));
                if !previous {
                    assert(read == key.1);
                    assert(!before.contains_timestamp(key.1 + 1));
                    right = state.1;
                    state.1 = None;
                } else {
                    assert(read != key.1);
                    assert(!state.1.is_some());
                }
                assert forall|t: nat| #[trigger] after.get_value(t) == Some(false)
                    implies t == key.1 by {
                    assert(t != read + 1);
                    assert(before.get_value(t) == Some(false));
                }
                assert(FlagState::inv(key, state));
            }
        });
        (taken, Tracked(right))
    }
}

} // verus!
