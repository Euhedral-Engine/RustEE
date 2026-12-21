//! Bitmap construction for allocator tests.

#[cfg(test)]
use crate::pool::banked_lifo::StorageError;

#[cfg(test)]
use super::AvailableSlots;

#[cfg(test)]
impl AvailableSlots {
    pub(in crate::pool::size_class_pool) fn try_new(capacity: u32) -> Result<Self, StorageError> {
        let words = Self::reserve_words(capacity)?;
        Ok(Self::initialize(capacity, words))
    }
}
