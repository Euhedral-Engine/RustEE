use super::{NONE, Slab, Slot};
use std::fmt;
use std::iter::Enumerate;
use std::slice::{Iter, IterMut};
use std::vec::Drain;

impl<T> Slab<T> {
    /// Iterates over `(index, &T)` for every occupied slot in increasing index order.
    pub fn iter(&self) -> SlabIter<'_, T> {
        SlabIter {
            inner: self.slots.iter().enumerate(),
            remaining: self.len,
        }
    }

    /// Iterates over `(index, &mut T)` for every occupied slot in increasing index order.
    pub fn iter_mut(&mut self) -> SlabIterMut<'_, T> {
        SlabIterMut {
            inner: self.slots.iter_mut().enumerate(),
            remaining: self.len,
        }
    }

    /// Removes and yields `(index, T)` for every occupied slot, leaving the slab empty while
    /// retaining its allocated capacity.
    ///
    /// Even if the returned iterator is dropped before completion, all remaining values are
    /// dropped and the slab is left empty and consistent.
    pub fn drain(&mut self) -> SlabDrain<'_, T> {
        let remaining = self.len;
        self.free_head = NONE;
        self.len = 0;
        self.clear_vacant_slots();
        SlabDrain {
            inner: self.slots.drain(..).enumerate(),
            remaining,
        }
    }
}

/// Iterator over `(usize, &T)` entries in a [`Slab`].
pub struct SlabIter<'a, T> {
    inner: Enumerate<Iter<'a, Slot<T>>>,
    remaining: usize,
}

impl<'a, T> Iterator for SlabIter<'a, T> {
    type Item = (usize, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        for (index, slot) in self.inner.by_ref() {
            if let Slot::Occupied(value) = slot {
                self.remaining -= 1;
                return Some((index, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<T> ExactSizeIterator for SlabIter<'_, T> {}

/// Mutable iterator over `(usize, &mut T)` entries in a [`Slab`].
pub struct SlabIterMut<'a, T> {
    inner: Enumerate<IterMut<'a, Slot<T>>>,
    remaining: usize,
}

impl<'a, T> Iterator for SlabIterMut<'a, T> {
    type Item = (usize, &'a mut T);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        for (index, slot) in self.inner.by_ref() {
            if let Slot::Occupied(value) = slot {
                self.remaining -= 1;
                return Some((index, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<T> ExactSizeIterator for SlabIterMut<'_, T> {}

/// Draining iterator over `(usize, T)` entries in a [`Slab`].
pub struct SlabDrain<'a, T> {
    inner: Enumerate<Drain<'a, Slot<T>>>,
    remaining: usize,
}

impl<T> Iterator for SlabDrain<'_, T> {
    type Item = (usize, T);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        for (index, slot) in self.inner.by_ref() {
            if let Slot::Occupied(value) = slot {
                self.remaining -= 1;
                return Some((index, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<T> ExactSizeIterator for SlabDrain<'_, T> {}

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
