// verus: proven
//! Invokes the actual callback and records its before and after states.

use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub tracked struct DrainHistory<T, C, S> {
    ghost _supplied: (C, Option<S>),
    ghost _deliveries: Seq<(C, T, C)>,
    ghost _checked: Seq<(S, T, bool, S)>,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
pub tracked struct Deliveries<T, C> {
    ghost _consumer: C,
    ghost _calls: Seq<(C, T, C)>,
}

impl<T, C> Deliveries<T, C> {
    pub closed spec fn consumer(&self) -> C {
        self._consumer
    }

    pub closed spec fn calls(&self) -> Seq<(C, T, C)> {
        self._calls
    }
}

impl<T, C, S> DrainHistory<T, C, S> {
    pub closed spec fn supplied(&self) -> (C, Option<S>) {
        self._supplied
    }

    pub closed spec fn deliveries(&self) -> Seq<(C, T, C)> {
        self._deliveries
    }

    pub closed spec fn delivered(&self) -> Seq<T> {
        self.deliveries().map_values(|call: (C, T, C)| call.1)
    }

    pub closed spec fn checked(&self) -> Seq<(S, T, bool, S)> {
        self._checked
    }

    pub(super) proof fn start(consume: C, stop: Option<S>) -> (tracked history: Self)
        ensures history.supplied() == (consume, stop),
            history.deliveries().len() == 0, history.checked().len() == 0, history.delivered().len() == 0,
    {
        Self { _supplied: (consume, stop), _deliveries: Seq::empty(), _checked: Seq::empty() }
    }

    pub proof fn into_deliveries(tracked self) -> (tracked receipt: Deliveries<T, C>)
        ensures receipt.consumer() == self.supplied().0, receipt.calls() == self.deliveries(),
    {
        Deliveries { _consumer: self._supplied.0, _calls: self._deliveries }
    }
}

/// The supplied consumer is callable for every payload at its current state.
#[verifier::prophetic]
pub closed spec fn consume_ready<T, C: FnMut(T)>(consume: C) -> bool {
    forall|value: T| #[trigger] call_requires(consume, (value,))
}

/// The supplied predicate is callable for every front value at its current state.
#[verifier::prophetic]
pub closed spec fn stop_ready<T, S: FnMut(&T) -> bool>(stop: S) -> bool {
    forall|value: &T| #[trigger] call_requires(stop, (value,))
}

pub broadcast proof fn prepare_consumer<T, C: FnMut(T)>(consume: C)
    requires forall|value: T| #[trigger] call_requires(consume, (value,)),
    ensures #[trigger] consume_ready(consume),
{}

pub broadcast proof fn prepare_stop<T, S: FnMut(&T) -> bool>(stop: S)
    requires forall|value: &T| #[trigger] call_requires(stop, (value,)),
    ensures #[trigger] stop_ready(stop),
{}

#[allow(dead_code, reason = "verified clients import this proof group")]
pub broadcast group prepare_callbacks {
    prepare_consumer,
    prepare_stop,
}

#[verifier::prophetic]
pub open spec fn stop_observation<T, S: FnMut(&T) -> bool>(observed: (S, T, bool, S)) -> bool {
    &&& observed.0 == observed.3
    &&& exists|value: &T| *value == observed.1 && #[trigger] call_ensures(observed.0, (value,), observed.2)
}

#[inline]
pub(super) fn invoke_stop<T, C, S: FnMut(&T) -> bool>(
    callback: &mut S, value: &T, Tracked(history): Tracked<&mut DrainHistory<T, C, S>>,
) -> (stopped: bool)
    requires stop_ready(*old(callback)),
    ensures
        final(history).supplied() == old(history).supplied(),
        stop_ready(*final(callback)),
        final(history).checked() == old(history).checked().push((*old(callback), *value, stopped, *final(callback))),
        final(history).deliveries() == old(history).deliveries(),
        final(history).delivered() == old(history).delivered(),
        stop_observation(final(history).checked().last()),
{
    let ghost before = *callback;
    let stopped = callback(value);
    proof {
        assert(call_ensures(before, (value,), stopped));
        let observed = (before, *value, stopped, *callback);
        assert(exists|input: &T| *input == observed.1
            && #[trigger] call_ensures(observed.0, (input,), observed.2)) by {
            assert(*value == observed.1);
            assert(call_ensures(observed.0, (value,), observed.2));
        }
        assert(stop_observation(observed));
        history._checked = history._checked.push(observed);
    }
    stopped
}

#[inline]
pub(super) fn invoke_consumer<T, C: FnMut(T), S>(
    callback: &mut C, item: T, Tracked(history): Tracked<&mut DrainHistory<T, C, S>>,
)
    requires consume_ready(*old(callback)),
    ensures
        final(history).supplied() == old(history).supplied(),
        consume_ready(*final(callback)),
        *final(callback) == *old(callback),
        final(history).deliveries() == old(history).deliveries().push((*old(callback), item, *final(callback))),
        final(history).checked() == old(history).checked(),
        final(history).delivered() == old(history).delivered().push(item),
        call_ensures(*old(callback), (item,), ()),
{
    let ghost before = *callback;
    let ghost input = item;
    callback(item);
    proof {
        assert(call_ensures(before, (input,), ()));
        let prior = history.delivered();
        history._deliveries = history._deliveries.push((before, input, *callback));
        assert(history.delivered() =~= prior.push(input));
    }
}

} // verus!
