// verus: proven
//! Keeps the supplied callbacks and records each invocation.

use vstd::prelude::*;

mod invocation;

#[cfg(verus_keep_ghost)]
pub use invocation::{consume_ready, prepare_callbacks, stop_observation, stop_ready};
use invocation::{invoke_consumer, invoke_stop};

verus! {

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub(super) struct Callbacks<T, C, S> {
    consume: C,
    predicate: Option<S>,
    _deliveries: Ghost<Seq<(C, T, C)>>,
    _checked: Ghost<Seq<(S, T, bool, S)>>,
}

impl<T, C: FnMut(T), S: FnMut(&T) -> bool> Callbacks<T, C, S> {
    pub(super) closed spec fn delivered(&self) -> Seq<T> {
        self._deliveries@.map_values(|call: (C, T, C)| call.1)
    }

    pub(super) closed spec fn deliveries(&self) -> Seq<(C, T, C)> {
        self._deliveries@
    }

    pub(super) closed spec fn checked(&self) -> Seq<(S, T, bool, S)> {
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
        &&& consume_ready(self.consumer())
        &&& self.has_predicate() ==> stop_ready(self.predicate().unwrap())
    }

    #[inline]
    pub(super) fn new(consume: C, predicate: Option<S>) -> (callbacks: Self)
        ensures
            callbacks.consumer() == consume,
            callbacks.predicate() == predicate,
            callbacks.has_predicate() == predicate.is_some(),
            callbacks.delivered().len() == 0,
            callbacks.deliveries().len() == 0,
            callbacks.checked().len() == 0,
            callbacks.ready() == (
                consume_ready(consume)
                && (predicate.is_some() ==> stop_ready(predicate.unwrap()))
            ),
    {
        Self { consume, predicate, _deliveries: Ghost(Seq::empty()), _checked: Ghost(Seq::empty()) }
    }

    #[inline]
    pub(super) fn test(&mut self, value: &T) -> (stopped: bool)
        requires old(self).ready(),
        ensures
            final(self).has_predicate() == old(self).has_predicate(),
            final(self).delivered() == old(self).delivered(),
            final(self).deliveries() == old(self).deliveries(),
            final(self).consumer() == old(self).consumer(),
            final(self).ready(),
            if old(self).has_predicate() {
                &&& final(self).checked() == old(self).checked().push((old(self).predicate().unwrap(), *value, stopped, final(self).predicate().unwrap()))
                &&& stop_observation(final(self).checked().last())
            } else {
                &&& !stopped
                &&& final(self).checked() == old(self).checked()
            },
    {
        let Some(test) = &mut self.predicate else {
            return false;
        };
        invoke_stop(test, value, &mut self._checked)
    }

    #[inline]
    pub(super) fn deliver(&mut self, item: T)
        requires old(self).ready(),
        ensures
            final(self).predicate() == old(self).predicate(),
            final(self).has_predicate() == old(self).has_predicate(),
            final(self).ready(),
            final(self).deliveries() == old(self).deliveries().push((old(self).consumer(), item, final(self).consumer())),
            final(self).checked() == old(self).checked(),
            final(self).delivered() == old(self).delivered().push(item),
            call_ensures(old(self).consumer(), (item,), ()),
    {
        let ghost before = self.delivered();
        invoke_consumer(&mut self.consume, item, &mut self._deliveries);
        proof { assert(self.delivered() =~= before.push(item)); }
    }

}

} // verus!
