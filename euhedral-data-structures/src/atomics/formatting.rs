use super::{CachePadded, PaddedAtomicLong, PaddedAtomicLongArray};
use std::fmt;

impl fmt::Debug for PaddedAtomicLong {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("PaddedAtomicLong")
            .field("value", &CachePadded::new(self.get_opaque()))
            .finish()
    }
}

impl fmt::Debug for PaddedAtomicLongArray {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = formatter.debug_list();
        if self.slots.logical_indexing() {
            list.entries((0..self.length()).map(|idx| self.load_logical(idx)));
        } else {
            list.entries((0..self.slots.array.len()).map(|idx| self.get_acquire(idx)));
        }
        list.finish()
    }
}
