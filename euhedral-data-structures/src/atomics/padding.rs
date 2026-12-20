use std::ops::{Deref, DerefMut};

mod get;
pub(crate) use get::padded_get;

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
