use super::Slab;
use std::fmt;

impl<T: fmt::Debug> fmt::Debug for Slab<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Slab")
            .field("slots", &self.slots)
            .field("free_head", &self.free_head)
            .field("len", &self.len)
            .finish()
    }
}
