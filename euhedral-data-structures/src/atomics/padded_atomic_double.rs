use super::{AtomicDouble, CachePadded};
use std::ops::Deref;

/// An [`AtomicDouble`] alone on its cache line (`PaddedAtomicDouble` upstream). All operations are
/// reached through `Deref`.
#[derive(Debug, Default)]
pub struct PaddedAtomicDouble(CachePadded<AtomicDouble>);

impl PaddedAtomicDouble {
    /// Creates a 128-byte cache-padded [`AtomicDouble`] initialized to `value`.
    pub fn new(value: f64) -> Self {
        Self(CachePadded::new(AtomicDouble::new(value)))
    }
}

impl Deref for PaddedAtomicDouble {
    type Target = AtomicDouble;

    #[inline]
    fn deref(&self) -> &AtomicDouble {
        &self.0
    }
}
