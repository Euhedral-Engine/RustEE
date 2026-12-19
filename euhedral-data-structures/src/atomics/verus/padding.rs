// verus: trusted
//! The specifications Verus proofs use for `CachePadded`. Verus cannot see inside it, so it is assumed to wrap the
//! value it is given and hand it back (`closable_count::padded_get`).

use crate::atomics::padding::CachePadded;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExCachePadded<T>(CachePadded<T>);

/// The value a `CachePadded` wraps.
pub uninterp spec fn padded_inner<T>(padded: CachePadded<T>) -> T;

#[verifier::external_fn_specification]
pub const fn ex_cache_padded_new<T>(value: T) -> (padded: CachePadded<T>)
    ensures
        padded_inner(padded) == value,
{
    CachePadded::new(value)
}

} // verus!
