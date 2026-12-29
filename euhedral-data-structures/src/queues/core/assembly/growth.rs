// verus: proven
//! Only an unbounded core can acquire and install a successor.

use super::{Core, SlotStorage, padded_get};
use vstd::prelude::*;

verus! {

#[repr(transparent)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues::core) struct Growing<'a, T, S: SlotStorage<T>>(&'a Core<T, S>);

impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    pub(in crate::queues::core) closed spec fn target(&self) -> &'a Core<T, S> {
        self.0
    }

    #[verifier::type_invariant]
    spec fn unbounded(&self) -> bool {
        self.target().bounded_capacity().is_none()
    }

    #[inline(always)]
    pub(in crate::queues::core) fn core(&self) -> (core: &'a Core<T, S>)
        ensures core == self.target(), core.bounded_capacity().is_none(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        self.0
    }
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    pub(in crate::queues::core) fn growing<'a>(&'a self) -> (result: Option<Growing<'a, T, S>>)
        ensures
            result.is_none() == self.bounded_capacity().is_some(),
            result matches Some(growth) ==> growth.target() == self,
        opens_invariants none
        no_unwind
    {
        if padded_get(&self.config).is_bounded() {
            None
        } else {
            Some(Growing(self))
        }
    }
}

} // verus!
