// verus: proven
//! Invokes the actual callback and records its before and after states.

use vstd::prelude::*;

verus! {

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
    exists|value: &T| *value == observed.1 && #[trigger] call_ensures(observed.0, (value,), observed.2)
}

#[inline]
pub(super) fn invoke_stop<T, S: FnMut(&T) -> bool>(
    callback: &mut S, value: &T, _trace: &mut Ghost<Seq<(S, T, bool, S)>>,
) -> (stopped: bool)
    requires stop_ready(*old(callback)),
    ensures
        stop_ready(*final(callback)),
        final(_trace)@ == old(_trace)@.push((*old(callback), *value, stopped, *final(callback))),
        stop_observation(final(_trace)@.last()),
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
        *_trace = Ghost(_trace@.push(observed));
    }
    stopped
}

#[inline]
pub(super) fn invoke_consumer<T, C: FnMut(T)>(
    callback: &mut C, item: T, _trace: &mut Ghost<Seq<(C, T, C)>>,
)
    requires consume_ready(*old(callback)),
    ensures
        consume_ready(*final(callback)),
        final(_trace)@ == old(_trace)@.push((*old(callback), item, *final(callback))),
        call_ensures(*old(callback), (item,), ()),
{
    let ghost before = *callback;
    let ghost input = item;
    callback(item);
    proof {
        assert(call_ensures(before, (input,), ()));
        *_trace = Ghost(_trace@.push((before, input, *callback)));
    }
}

} // verus!
