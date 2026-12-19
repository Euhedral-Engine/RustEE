use std::ops::{Deref, DerefMut};

/// Aligns and pads `T` to 128 bytes so neighbouring values never share a cache line (or the adjacent
/// line the hardware prefetcher pairs with it).
#[derive(Debug, Default)]
#[repr(align(128))]
pub struct CachePadded<T>(pub T);

impl<T> CachePadded<T> {
    /// Wraps `value` in a 128-byte aligned cache-line pad.
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }
}

impl<T> Deref for CachePadded<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for CachePadded<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

// The specifications Verus proofs use for `CachePadded`. Verus cannot see inside it, so it is assumed to
// wrap the value it is given and hand it back (`padded_get`).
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
