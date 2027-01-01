// verus: proven

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::frac::FractionRA;

verus! {

broadcast use group_view_history;

const UNREGISTERED: u8 = 0;
const REGISTERING: u8 = 1;
pub(super) const REGISTERED: u8 = 2;
pub(super) const COMPLETE: u8 = 3;

pub(super) type CountObligation = Resource<FractionRA>;
type State = (AtomicPointsTo<u8>, (Ghost<nat>, Option<CountObligation>));
type Key = (CellId, nat, Loc);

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
        &&& state.0.loc() == key.0
        &&& ordered_state(state.0.hist(), key.1, state.1.0@)
        &&& state.1.1.is_some() == (
            state.0.hist().value(state.1.0@) == REGISTERED
            || state.0.hist().value(state.1.0@) == UNREGISTERED
        )
        &&& state.1.1 matches Some(count) ==> count.loc() == key.2 && count.value() == FractionRA::Frac(1real)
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
        let tracked count = Resource::alloc(FractionRA::Frac(1real));
        let ghost key = (phase.loc(), start, count.loc());
        proof {
            let history = points.hist();
            assert(history.get(start) == Some((UNREGISTERED, initial@)));
            assert forall|t: nat| #[trigger] history.contains_timestamp(t) <==> t == start by {
                if t != start && history.contains_timestamp(t) {
                    assert(history.get(t).is_some());
                }
            }
        }
        let tracked history = ObjectiveInvariant::new(key, (points, (Ghost(start), Some(count))), 0);
        Self { phase, history: Tracked(history) }
    }

    pub(super) closed spec fn obligation(&self) -> Loc { self.history@.constant().2 }

    pub(super) open spec fn owns_count(&self, count: CountObligation) -> bool {
        count.loc() == self.obligation() && count.value() == FractionRA::Frac(1real)
    }

    fn advance(
        &self, current: u8, next: u8, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(input): Tracked<Option<CountObligation>>,
    )
        -> (result: (Result<u8, u8>, Tracked<Option<CountObligation>>))
        requires
            next <= REGISTERED, valid_step(current, next),
            input.is_some() == (next == REGISTERED),
            input matches Some(obligation) ==> self.owns_count(obligation),
        ensures
            match result.0 {
                Ok(observed) => observed == current
                    && result.1@.is_some() == (next == REGISTERING)
                    && (result.1@ matches Some(obligation) ==> self.owns_count(obligation)),
                Err(observed) => observed <= COMPLETE && observed != current && result.1@ == input,
            },
    {
        let tracked mut count = input;
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let ghost tip = state.1.0@;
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
                        state.1.0 = Ghost(tip + 1);
                        assert(before.value(tip) == observed);
                        if next == REGISTERED {
                            state.1.1 = Some(count.tracked_take());
                        } else {
                            count = Some(state.1.1.tracked_take());
                        }
                    },
                    Err(observed) => {
                        assert(before.get_value(update.load_timestamp) == Some(observed));
                        assert(before.value(update.load_timestamp) == observed);
                    },
                }
            }
        });
        (result, Tracked(count))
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
        decrement: impl FnOnce(Tracked<CountObligation>),
        publish: impl FnOnce(H),
    ) -> (outcome: Option<bool>)
        requires
            increment.requires(()), publish.requires((handle,)),
            forall|count: Tracked<CountObligation>| self.owns_count(count@) ==>
                #[trigger] decrement.requires((count,)),
        ensures
            outcome == Some(true) ==> increment.ensures((), ()) && publish.ensures((handle,), ()),
            outcome == Some(false) ==> increment.ensures((), ())
                && exists|count: Tracked<CountObligation>| self.owns_count(count@)
                    && #[trigger] decrement.ensures((count,), ()),
    {
        let tracked mut view = ViewSeen::new();
        let (started, Tracked(count)) = self.advance(
            UNREGISTERED, REGISTERING, Tracked(&mut view), Tracked(None),
        );
        if started.is_err() {
            return None;
        }
        increment();
        let (settled, Tracked(count)) = self.advance(
            REGISTERING, REGISTERED, Tracked(&mut view), Tracked(count),
        );
        if settled.is_err() {
            let tracked remaining = count.tracked_unwrap();
            decrement(Tracked(remaining));
            return Some(false);
        }
        publish(handle);
        Some(true)
    }

    pub(super) fn finish(
        &self,
        remove: impl FnOnce(Tracked<CountObligation>),
        on_first: impl FnOnce(),
    ) -> (outcome: (bool, Ghost<u8>))
        requires
            on_first.requires(()),
            forall|count: Tracked<CountObligation>| self.owns_count(count@) ==>
                #[trigger] remove.requires((count,)),
        ensures
            outcome.0 == (outcome.1@ != COMPLETE),
            outcome.1@ <= COMPLETE,
            outcome.0 ==> on_first.ensures((), ()),
            outcome.1@ == REGISTERED ==> exists|count: Tracked<CountObligation>|
                self.owns_count(count@) && #[trigger] remove.ensures((count,), ()),
    {
        proof { use_type_invariant(self); }
        let tracked mut view = ViewSeen::new();
        let previous;
        let tracked mut count = None;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let ghost tip = state.1.0@;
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
                state.1.0 = Ghost(tip + 1);
                if observed == REGISTERED {
                    count = Some(state.1.1.tracked_take());
                } else {
                    state.1.1 = None;
                }
            }
        });
        if previous == REGISTERED {
            let tracked remaining = count.tracked_unwrap();
            remove(Tracked(remaining));
        }
        let first = previous != COMPLETE;
        if first {
            on_first();
        }
        (first, Ghost(previous))
    }
}

} // verus!
