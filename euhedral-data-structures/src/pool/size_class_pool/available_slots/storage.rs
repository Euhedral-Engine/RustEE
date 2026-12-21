//! Fallible allocation of the physical bitmap.

use std::alloc::Layout;

use crate::pool::banked_lifo::StorageError;

use super::{AvailableSlots, PhysicalWord};

impl AvailableSlots {
    pub(in crate::pool::size_class_pool) fn check_layout(
        capacity: u32,
    ) -> Result<(), StorageError> {
        Layout::array::<PhysicalWord>(capacity.div_ceil(64) as usize).map_err(|_| StorageError)?;
        Ok(())
    }

    pub(in crate::pool::size_class_pool) fn try_new(capacity: u32) -> Result<Self, StorageError> {
        let mut words = Vec::new();
        words
            .try_reserve_exact(capacity.div_ceil(64) as usize)
            .map_err(|_| StorageError)?;
        Ok(Self::initialize(capacity, words))
    }
}
