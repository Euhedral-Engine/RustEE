use super::{
    AtomicDouble, CachePadded, PaddedAtomicDoubleArray, PaddedAtomicLong, PaddedAtomicLongArray,
};
use std::fmt;

impl<T: fmt::Debug> fmt::Debug for CachePadded<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("CachePadded").field(&self.0).finish()
    }
}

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

impl fmt::Debug for AtomicDouble {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("AtomicDouble")
            .field("bits", &self.get_opaque().to_bits())
            .finish()
    }
}

impl fmt::Debug for PaddedAtomicDoubleArray {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = formatter.debug_list();
        if self.slots.logical_indexing() {
            list.entries((0..self.length()).map(|idx| self.slots.logical_slot(idx).get_acquire()));
        } else {
            list.entries((0..self.slots.array.len()).map(|idx| self.get_acquire(idx)));
        }
        list.finish()
    }
}
