// verus: proven

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

const UNREGISTERED: u8 = 0;
const REGISTERING: u8 = 1;
pub(super) const REGISTERED: u8 = 2;
pub(super) const COMPLETE: u8 = 3;

type State = (AtomicPointsTo<u8>, Ghost<nat>);
type Key = (CellId, nat);

spec fn valid_step(before: u8, after: u8) -> bool {
    after == COMPLETE || (after <= REGISTERED && after as int == before as int + 1)
}

spec fn ordered_state(history: AtomicHistory<u8>, start: nat, tip: nat) -> bool {
    &&& start <= tip
    &&& history.get_value(start) == Some(UNREGISTERED)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) <==> start <= t <= tip
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> history.value(t) <= COMPLETE
    &&& forall|t: nat| #![trigger history.value((t - 1) as nat), history.value(t)]
        start < t <= tip ==> valid_step(history.value((t - 1) as nat), history.value(t))
    &&& forall|a: nat, b: nat| #![trigger history.value(a), history.value(b)]
        start <= a < b <= tip ==> history.value(a) < history.value(b) || history.value(b) == COMPLETE
}

struct RegistrationState;

impl InvariantPredicate<Key, State> for RegistrationState {
    closed spec fn inv(key: Key, state: State) -> bool {
        state.0.loc() == key.0 && ordered_state(state.0.hist(), key.1, state.1@)
    }
}

proof fn append_state(
    before: AtomicHistory<u8>,
    after: AtomicHistory<u8>,
    start: nat,
    tip: nat,
    source: nat,
    next: u8,
    witness: UpdateData,
)
    requires
        ordered_state(before, start, tip),
        before.contains_timestamp(source),
        !before.contains_timestamp(source + 1),
        after == before.insert(source + 1, next, witness.store_message_view),
        next <= COMPLETE,
        valid_step(before.value(source), next),
    ensures source == tip, ordered_state(after, start, tip + 1),
{
    if source < tip {
        assert(before.contains_timestamp(source + 1));
    }
    assert forall|t: nat| #[trigger] after.contains_timestamp(t) <==> start <= t <= tip + 1 by {
        if t != tip + 1 {
            assert(before.contains_timestamp(t) <==> start <= t <= tip);
        }
    }
    assert forall|t: nat| after.contains_timestamp(t) implies #[trigger] after.value(t) <= COMPLETE by {
        if t != tip + 1 {
            assert(after.value(t) == before.value(t));
        }
    }
    assert forall|t: nat| #![trigger after.value((t - 1) as nat), after.value(t)]
        start < t <= tip + 1 implies valid_step(after.value((t - 1) as nat), after.value(t))
    by {
        if t <= tip {
            assert(after.value((t - 1) as nat) == before.value((t - 1) as nat));
            assert(after.value(t) == before.value(t));
        } else {
            assert(after.value((t - 1) as nat) == before.value(tip));
            assert(after.value(t) == next);
        }
    }
    assert forall|a: nat, b: nat| #![trigger after.value(a), after.value(b)]
        start <= a < b <= tip + 1 implies after.value(a) < after.value(b) || after.value(b) == COMPLETE
    by {
        if b == tip + 1 {
            assert(after.value(a) == before.value(a));
            if a < tip {
                assert(before.value(a) < before.value(tip) || before.value(tip) == COMPLETE);
            }
        } else {
            assert(after.value(a) == before.value(a));
            assert(after.value(b) == before.value(b));
        }
    }
}

pub(super) struct Registration {
    phase: PAtomicWeakU8,
    #[allow(dead_code, reason = "ghost history for the registration atomic")]
    history: Tracked<ObjectiveInvariant<Key, State, RegistrationState>>,
}

impl Registration {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.phase.loc() == self.history@.constant().0
    }

    pub(super) const fn new() -> (registration: Self) {
        let (phase, Tracked(points), Tracked(initial), Ghost(start)) = PAtomicWeakU8::new(UNREGISTERED);
        let ghost key = (phase.loc(), start);
        proof {
            let history = points.hist();
            assert(history.get(start) == Some((UNREGISTERED, initial@)));
            assert forall|t: nat| #[trigger] history.contains_timestamp(t) <==> t == start by {
                if t != start && history.contains_timestamp(t) {
                    assert(history.get(t).is_some());
                }
            }
        }
        let tracked history = ObjectiveInvariant::new(key, (points, Ghost(start)), 0);
        Self { phase, history: Tracked(history) }
    }

    fn advance(&self, current: u8, next: u8, Tracked(view): Tracked<&mut ViewSeen>)
        -> (result: Result<u8, u8>)
        requires next <= REGISTERED, valid_step(current, next),
        ensures match result {
            Ok(observed) => observed == current,
            Err(observed) => observed <= COMPLETE && observed != current,
        },
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let ghost tip = state.1@;
            let ghost start = self.history@.constant().1;
            let (outcome, Ghost(update)) = self.phase.compare_exchange(
                current, next, Ordering::SeqCst, Ordering::SeqCst,
                Tracked(view), Tracked(&mut state.0),
            );
            result = outcome;
            proof {
                match outcome {
                    Ok(observed) => {
                        let source = update.load_timestamp;
                        assert(before.get_value(source) == Some(observed));
                        append_state(before, state.0.hist(), start, tip, source, next, update);
                        state.1 = Ghost(tip + 1);
                    },
                    Err(observed) => {
                        assert(before.get_value(update.load_timestamp) == Some(observed));
                        assert(before.value(update.load_timestamp) == observed);
                    },
                }
            }
        });
        result
    }

    #[inline]
    pub(super) fn is_complete(&self, order: Ordering) -> bool
        requires order == Ordering::Acquire || order == Ordering::SeqCst,
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let complete;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let (observed, _) = self.phase.load(order, Tracked(&mut view), Tracked(&state.0));
            complete = observed == COMPLETE;
        });
        complete
    }

    pub(super) fn publish<H>(
        &self,
        handle: H,
        increment: impl FnOnce(),
        decrement: impl FnOnce(),
        publish: impl FnOnce(H),
    ) -> (outcome: Option<bool>)
        requires increment.requires(()), decrement.requires(()), publish.requires((handle,)),
        ensures
            outcome == Some(true) ==> increment.ensures((), ()) && publish.ensures((handle,), ()),
            outcome == Some(false) ==> increment.ensures((), ()) && decrement.ensures((), ()),
    {
        let tracked mut view = ViewSeen::new();
        if self.advance(UNREGISTERED, REGISTERING, Tracked(&mut view)).is_err() {
            return None;
        }
        increment();
        if self.advance(REGISTERING, REGISTERED, Tracked(&mut view)).is_err() {
            decrement();
            return Some(false);
        }
        publish(handle);
        Some(true)
    }

    pub(super) fn finish(&self, remove: impl FnOnce()) -> (outcome: (bool, Ghost<u8>))
        requires remove.requires(()),
        ensures
            outcome.0 == (outcome.1@ != COMPLETE),
            outcome.1@ <= COMPLETE,
            outcome.1@ == REGISTERED ==> remove.ensures((), ()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let previous;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let ghost tip = state.1@;
            let ghost start = self.history@.constant().1;
            let (observed, Ghost(update)) = self.phase.swap(
                COMPLETE, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut state.0),
            );
            previous = observed;
            proof {
                let source = update.load_timestamp;
                assert(before.get_value(source) == Some(observed));
                assert(before.value(source) == observed);
                append_state(before, state.0.hist(), start, tip, source, COMPLETE, update);
                state.1 = Ghost(tip + 1);
            }
        });
        if previous == REGISTERED {
            remove();
        }
        (previous != COMPLETE, Ghost(previous))
    }
}

} // verus!
