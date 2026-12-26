// verus: proven
use std::ops::{Deref, DerefMut};
use vstd::prelude::*;

mod get;
pub(crate) use get::padded_get;

/// Aligns and pads `T` to 128 bytes so neighbouring values never share a cache line (or the adjacent
/// line the hardware prefetcher pairs with it).
#[repr(align(128))]
#[verus_verify]
pub struct CachePadded<T>(pub T);

#[verus_verify]
impl<T> CachePadded<T> {
    /// Wraps `value` in a 128-byte aligned cache-line pad.
    #[inline]
    #[verus_spec(padded =>
        ensures padded.0 == value,
        opens_invariants none
        no_unwind
    )]
    pub const fn new(value: T) -> Self {
        Self(value)
    }
}

verus! {

impl<T> Deref for CachePadded<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> (inner: &T)
        ensures *inner == self.0,
    {
        &self.0
    }
}

impl<T> DerefMut for CachePadded<T> {
    #[inline]
    fn deref_mut(&mut self) -> (inner: &mut T)
        ensures
            *inner == old(self).0,
            final(self).0 == *final(inner),
    {
        &mut self.0
    }
}

impl<T: Default> Default for CachePadded<T> {
    fn default() -> (padded: Self)
        ensures call_ensures(T::default, (), padded.0),
    {
        Self(T::default())
    }
}

} // verus!
