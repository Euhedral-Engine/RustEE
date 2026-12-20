// verus: proven
//! Keeps the supplied callbacks and records each invocation.

use vstd::prelude::*;

verus! {

#[verifier::prophetic]
pub open spec fn stop_observation<T, S: FnMut(&T) -> bool>(observed: (S, T, bool)) -> bool {
    exists|value: &T| *value == observed.1 && #[trigger] call_ensures(observed.0, (value,), observed.2)
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub(super) struct Callbacks<T, C, S> {
    consume: C,
    predicate: Option<S>,
    _delivered: Ghost<Seq<T>>,
    _checked: Ghost<Seq<(S, T, bool)>>,
}

impl<T, C: FnMut(T), S: FnMut(&T) -> bool> Callbacks<T, C, S> {
    pub(super) closed spec fn delivered(&self) -> Seq<T> {
        self._delivered@
    }

    pub(super) closed spec fn checked(&self) -> Seq<(S, T, bool)> {
        self._checked@
    }

    pub(super) closed spec fn predicate(&self) -> Option<S> {
        self.predicate
    }

    pub(super) closed spec fn consumer(&self) -> C {
        self.consume
    }

    pub(super) closed spec fn has_predicate(&self) -> bool {
        self.predicate.is_some()
    }

    #[verifier::prophetic]
    pub(super) closed spec fn ready(&self) -> bool {
        &&& forall|f: C, value: T| #[trigger] call_requires(f, (value,))
        &&& self.has_predicate() ==> forall|f: S, value: &T| #[trigger] call_requires(f, (value,))
    }

    #[inline]
    pub(super) fn new(consume: C, predicate: Option<S>) -> (callbacks: Self)
        ensures
            callbacks.has_predicate() == predicate.is_some(),
            callbacks.delivered().len() == 0,
            callbacks.checked().len() == 0,
            callbacks.ready() == (
                (forall|f: C, value: T| #[trigger] call_requires(f, (value,)))
                && (predicate.is_some() ==> forall|f: S, value: &T| #[trigger] call_requires(f, (value,)))
            ),
    {
        Self { consume, predicate, _delivered: Ghost(Seq::empty()), _checked: Ghost(Seq::empty()) }
    }

    #[inline]
    pub(super) fn test(&mut self, value: &T) -> (stopped: bool)
        requires old(self).ready(),
        ensures
            final(self).has_predicate() == old(self).has_predicate(),
            final(self).delivered() == old(self).delivered(),
            if old(self).has_predicate() {
                &&& final(self).checked() == old(self).checked().push((old(self).predicate().unwrap(), *value, stopped))
                &&& stop_observation(final(self).checked().last())
            } else {
                &&& !stopped
                &&& final(self).checked() == old(self).checked()
            },
    {
        let Some(test) = &mut self.predicate else {
            return false;
        };
        let ghost observer = *test;
        let stopped = test(value);
        proof {
            assert(call_ensures(observer, (value,), stopped));
            let observed = (observer, *value, stopped);
            assert(exists|input: &T| *input == observed.1
                && #[trigger] call_ensures(observed.0, (input,), observed.2)) by {
                assert(*value == observed.1);
                assert(call_ensures(observed.0, (value,), observed.2));
            }
            assert(stop_observation(observed));
            self._checked = Ghost(self._checked@.push(observed));
        }
        stopped
    }

    #[inline]
    pub(super) fn deliver(&mut self, item: T)
        requires old(self).ready(),
        ensures
            final(self).has_predicate() == old(self).has_predicate(),
            final(self).checked() == old(self).checked(),
            final(self).delivered() == old(self).delivered().push(item),
            call_ensures(old(self).consumer(), (item,), ()),
    {
        let ghost observe = self.consume;
        (self.consume)(item);
        proof {
            assert(call_ensures(observe, (item,), ()));
            self._delivered = Ghost(self._delivered@.push(item));
        }
    }

    pub(super) proof fn remain_ready(&self)
        requires
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
            self.has_predicate() ==> forall|f: S, value: &T| #[trigger] call_requires(f, (value,)),
        ensures self.ready(),
    {}
}

} // verus!
