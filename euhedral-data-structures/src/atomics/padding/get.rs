// verus: proven
use super::CachePadded;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;

verus! {

/// Borrows the value a `CachePadded` wraps.
pub(crate) fn padded_get<T>(padded: &CachePadded<T>) -> (inner: &T)
    ensures
        *inner == padded_inner(*padded),
    opens_invariants none
    no_unwind
{
    &padded.0
}

} // verus!
