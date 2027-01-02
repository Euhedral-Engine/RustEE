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

pub(super) const UNREGISTERED: u8 = 0;
const REGISTERING: u8 = 1;
pub(super) const REGISTERED: u8 = 2;
pub(super) const COMPLETE: u8 = 3;

pub(super) tracked struct IncrementPermit {
    tracked _resource: Resource<FractionRA>,
}

pub(super) tracked struct CountObligation {
    tracked _resource: Resource<FractionRA>,
}

type State = (AtomicPointsTo<u8>, (Ghost<nat>, (Option<Resource<FractionRA>>, Option<Resource<FractionRA>>)));
type Key = (CellId, nat, Loc);
type PhaseUpdate = (Result<u8, u8>, Tracked<Option<IncrementPermit>>, Tracked<Option<CountObligation>>);

spec fn owns_resource(resource: Resource<FractionRA>, id: Loc) -> bool {
    resource.loc() == id && resource.value() == FractionRA::Frac(1real)
}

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
        &&& state.1.1.0.is_some() == (state.0.hist().value(state.1.0@) == UNREGISTERED)
        &&& state.1.1.1.is_some() == (state.0.hist().value(state.1.0@) == REGISTERED)
        &&& state.1.1.0 matches Some(reservation) ==> owns_resource(reservation, key.2)
        &&& state.1.1.1 matches Some(count) ==> owns_resource(count, key.2)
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
        let tracked history = ObjectiveInvariant::new(key, (points, (Ghost(start), (Some(count), None))), 0);
        Self { phase, history: Tracked(history) }
    }

    pub(super) closed spec fn obligation(&self) -> Loc { self.history@.constant().2 }

    pub(super) closed spec fn owns_count(&self, count: CountObligation) -> bool {
        owns_resource(count._resource, self.obligation())
    }

    pub(super) closed spec fn owns_increment(&self, permit: IncrementPermit) -> bool {
        owns_resource(permit._resource, self.obligation())
    }

    fn increment(
        &self,
        Tracked(permit): Tracked<IncrementPermit>,
        increment: impl FnOnce(Tracked<&IncrementPermit>),
    ) -> (count: Tracked<CountObligation>)
        requires
            self.owns_increment(permit),
            forall|p: Tracked<&IncrementPermit>| self.owns_increment(*p@) ==>
                #[trigger] increment.requires((p,)),
        ensures
            self.owns_count(count@),
            exists|p: Tracked<&IncrementPermit>| self.owns_increment(*p@)
                && #[trigger] increment.ensures((p,), ()),
    {
        increment(Tracked(&permit));
        Tracked(CountObligation { _resource: permit._resource })
    }

    fn advance(
        &self, current: u8, next: u8, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(input): Tracked<Option<CountObligation>>,
    )
        -> (result: PhaseUpdate)
        requires
            next <= REGISTERED, valid_step(current, next),
            input.is_some() == (next == REGISTERED),
            input matches Some(obligation) ==> self.owns_count(obligation),
        ensures
            match result.0 {
                Ok(observed) => observed == current
                    && result.1@.is_some() == (next == REGISTERING)
                    && (result.1@ matches Some(permit) ==> self.owns_increment(permit))
                    && result.2@.is_none(),
                Err(observed) => observed <= COMPLETE && observed != current
                    && result.1@.is_none() && result.2@ == input,
            },
    {
        let tracked mut count = input;
        let tracked mut permit = None;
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
                            state.1.1.1 = Some(count.tracked_take()._resource);
                        } else {
                            permit = Some(IncrementPermit { _resource: state.1.1.0.tracked_take() });
                        }
                    },
                    Err(observed) => {
                        assert(before.get_value(update.load_timestamp) == Some(observed));
                        assert(before.value(update.load_timestamp) == observed);
                    },
                }
            }
        });
        (result, Tracked(permit), Tracked(count))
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
        increment: impl FnOnce(Tracked<&IncrementPermit>),
        decrement: impl FnOnce(Tracked<CountObligation>),
        publish: impl FnOnce(H),
    ) -> (outcome: (Option<bool>, Ghost<Option<u8>>))
        requires
            publish.requires((handle,)),
            forall|permit: Tracked<&IncrementPermit>| self.owns_increment(*permit@) ==>
                #[trigger] increment.requires((permit,)),
            forall|count: Tracked<CountObligation>| self.owns_count(count@) ==>
                #[trigger] decrement.requires((count,)),
        ensures
            outcome.0.is_none() == outcome.1@.is_some(),
            outcome.1@ matches Some(observed) ==> UNREGISTERED < observed <= COMPLETE,
            outcome.0 == Some(true) ==> publish.ensures((handle,), ()),
            outcome.0.is_some() ==> exists|permit: Tracked<&IncrementPermit>|
                self.owns_increment(*permit@) && #[trigger] increment.ensures((permit,), ()),
            outcome.0 == Some(false) ==> exists|count: Tracked<CountObligation>|
                self.owns_count(count@) && #[trigger] decrement.ensures((count,), ()),
    {
        let tracked mut view = ViewSeen::new();
        let (started, Tracked(permit), _) = self.advance(
            UNREGISTERED, REGISTERING, Tracked(&mut view), Tracked(None),
        );
        if let Err(_observed) = started {
            return (None, Ghost(Some(_observed)));
        }
        let tracked permit = permit.tracked_unwrap();
        let Tracked(count) = self.increment(Tracked(permit), increment);
        let (settled, _, Tracked(count)) = self.advance(
            REGISTERING, REGISTERED, Tracked(&mut view), Tracked(Some(count)),
        );
        if settled.is_err() {
            let tracked remaining = count.tracked_unwrap();
            decrement(Tracked(remaining));
            return (Some(false), Ghost(None));
        }
        publish(handle);
        (Some(true), Ghost(None))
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
                    count = Some(CountObligation { _resource: state.1.1.1.tracked_take() });
                } else {
                    state.1.1.0 = None;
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
