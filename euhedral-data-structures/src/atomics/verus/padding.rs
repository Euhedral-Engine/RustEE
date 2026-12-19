//! The specifications Verus proofs use for `CachePadded`. Verus cannot see inside it, so it is assumed to wrap the
//! value it is given and hand it back (`padded_get`).

use crate::atomics::padding::CachePadded;
#[allow(
    unused_imports,
    reason = "the prelude is used by the verification macro, which the plain build strips"
)]
use vstd::prelude::*;

verus! {

// Specifications only, so they exist only where Verus builds the crate.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExCachePadded<T>(CachePadded<T>);

/// The value a `CachePadded` wraps.
pub uninterp spec fn padded_inner<T>(padded: CachePadded<T>) -> T;

#[cfg(verus_keep_ghost)]
#[verifier::external_fn_specification]
pub const fn ex_cache_padded_new<T>(value: T) -> (padded: CachePadded<T>)
    ensures
        padded_inner(padded) == value,
{
    CachePadded::new(value)
}

/// Borrows the value a `CachePadded` wraps.
#[verifier::external_body]
pub(crate) fn padded_get<T>(padded: &CachePadded<T>) -> (inner: &T)
    ensures
        *inner == padded_inner(*padded),
    opens_invariants none
{
    &padded.0
}

} // verus!
