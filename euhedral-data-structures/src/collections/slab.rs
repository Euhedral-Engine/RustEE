//! Dense slot table with an intrusive `O(1)` free list and stable `usize` indices.

use std::iter::Enumerate;
use std::mem::replace;
use std::ops::{Index, IndexMut};
use std::slice::{Iter, IterMut};
use std::vec::Drain;

/// Sentinel marking the end of the intrusive vacant-slot free list.
const NONE: usize = usize::MAX;

#[derive(Clone, Debug)]
enum Slot<T> {
    Occupied(T),
    Vacant { next_free: usize },
}

/// A dense slot table storing values `T` at stable `usize` indices with `O(1)` insert, remove,
/// and indexed access.
///
/// Vacant slots form an intrusive LIFO free list stored inside the `Slot<T>` enum itself, avoiding
/// a second backing allocation. Once the slab reaches its high-water mark (or is preallocated with
/// [`with_capacity`](Self::with_capacity)), steady-state inserts and removes perform zero heap
/// allocations.
///
/// # Complexity
///
/// - [`insert`](Self::insert), [`insert_with`](Self::insert_with), [`remove`](Self::remove),
///   [`get`](Self::get), [`get_mut`](Self::get_mut), [`contains`](Self::contains),
///   [`len`](Self::len), [`is_empty`](Self::is_empty): `O(1)`.
/// - [`iter`](Self::iter), [`iter_mut`](Self::iter_mut), [`drain`](Self::drain),
///   [`clear`](Self::clear): `O(high_water)`.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Clone, Debug)]
pub struct Slab<T> {
    slots: Vec<Slot<T>>,
    free_head: usize,
    len: usize,
}

impl<T> Default for Slab<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Slab<T> {
    /// Creates an empty slab without preallocating.
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_head: NONE,
            len: 0,
        }
    }

    /// Creates an empty slab with capacity for at least `capacity` slots without reallocating.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            slots: Vec::with_capacity(capacity),
            free_head: NONE,
            len: 0,
        }
    }

    /// Returns the number of currently occupied slots.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no slots are occupied.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the total number of slots the backing vector can hold without reallocating.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    /// Reserves capacity for at least `additional` more elements to be inserted without
    /// reallocating, taking already-vacant slots in the free list into account.
    pub fn reserve(&mut self, additional: usize) {
        let vacant = self.slots.len() - self.len;
        if additional > vacant {
            self.slots.reserve(additional - vacant);
        }
    }

    /// Returns the slot index that the next [`insert`](Self::insert) will assign.
    #[inline]
    pub fn next_index(&self) -> usize {
        if self.free_head != NONE {
            self.free_head
        } else {
            self.slots.len()
        }
    }

    /// Inserts `value` into a vacant slot (or appends a new slot) and returns its stable index.
    #[inline]
    pub fn insert(&mut self, value: T) -> usize {
        self.insert_with(|_| value)
    }

    /// Constructs a value knowing the slot index it will occupy and inserts it, returning that
    /// index.
    ///
    /// If `f` panics, the slab is left unchanged.
    #[inline]
    pub fn insert_with(&mut self, f: impl FnOnce(usize) -> T) -> usize {
        let index = self.next_index();
        let value = f(index);
        if self.free_head != NONE {
            let previous = replace(&mut self.slots[index], Slot::Occupied(value));
            match previous {
                Slot::Vacant { next_free } => self.free_head = next_free,
                Slot::Occupied(_) => unreachable!("free list pointed to an occupied slot"),
            }
        } else {
            self.slots.push(Slot::Occupied(value));
        }
        self.len += 1;
        index
    }

    /// Removes and returns the value at `index`, or `None` if `index` is out of bounds or vacant.
    #[inline]
    pub fn remove(&mut self, index: usize) -> Option<T> {
        let slot = self.slots.get_mut(index)?;
        if matches!(slot, Slot::Vacant { .. }) {
            return None;
        }
        let previous = replace(
            slot,
            Slot::Vacant {
                next_free: self.free_head,
            },
        );
        self.free_head = index;
        self.len -= 1;
        match previous {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => unreachable!("checked occupied above"),
        }
    }

    /// Returns a reference to the value at `index`, or `None` if out of bounds or vacant.
    #[inline]
    pub fn get(&self, index: usize) -> Option<&T> {
        match self.slots.get(index)? {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        }
    }

    /// Returns a mutable reference to the value at `index`, or `None` if out of bounds or vacant.
    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        match self.slots.get_mut(index)? {
            Slot::Occupied(value) => Some(value),
            Slot::Vacant { .. } => None,
        }
    }

    /// Returns `true` if `index` refers to an occupied slot.
    #[inline]
    pub fn contains(&self, index: usize) -> bool {
        matches!(self.slots.get(index), Some(Slot::Occupied(_)))
    }

    /// Drops all occupied values and resets the slab to empty while keeping its allocated
    /// capacity.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.free_head = NONE;
        self.len = 0;
    }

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
        SlabDrain {
            inner: self.slots.drain(..).enumerate(),
            remaining,
        }
    }
}

impl<T> Index<usize> for Slab<T> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        self.get(index)
            .unwrap_or_else(|| panic!("slab index {index} is vacant or out of bounds"))
    }
}

impl<T> IndexMut<usize> for Slab<T> {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        self.get_mut(index)
            .unwrap_or_else(|| panic!("slab index {index} is vacant or out of bounds"))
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;

    #[test]
    fn empty_slab_returns_none_for_lookups_and_removals() {
        let mut slab = Slab::<u32>::new();
        assert!(slab.is_empty());
        assert_eq!(slab.len(), 0);
        assert_eq!(slab.get(0), None);
        assert_eq!(slab.get_mut(0), None);
        assert_eq!(slab.remove(0), None);
        assert!(!slab.contains(0));
        assert_eq!(slab.iter().count(), 0);
    }

    #[test]
    fn insert_remove_reuses_slots_lifo_without_reallocating() {
        let mut slab = Slab::with_capacity(4);
        let cap = slab.capacity();
        let a = slab.insert("a");
        let b = slab.insert("b");
        let c = slab.insert("c");
        let d = slab.insert("d");
        assert_eq!([a, b, c, d], [0, 1, 2, 3]);
        assert_eq!(slab.len(), 4);

        assert_eq!(slab.remove(b), Some("b"));
        assert_eq!(slab.remove(b), None);
        assert_eq!(slab.remove(d), Some("d"));
        assert_eq!(slab.len(), 2);
        assert!(!slab.contains(b));
        assert!(!slab.contains(d));
        assert_eq!(slab.get(a), Some(&"a"));
        assert_eq!(slab.get(c), Some(&"c"));

        // Reuses d then b (LIFO) with zero reallocations.
        assert_eq!(slab.insert("d2"), d);
        assert_eq!(slab.insert("b2"), b);
        assert_eq!(slab.capacity(), cap);
        assert_eq!(slab[d], "d2");
        assert_eq!(slab[b], "b2");
    }

    #[test]
    fn insert_with_supplies_assigned_index_and_is_panic_safe() {
        let mut slab = Slab::with_capacity(4);
        let first = slab.insert_with(|idx| (idx, 10));
        let second = slab.insert_with(|idx| (idx, 20));
        assert_eq!(slab[first], (0, 10));
        assert_eq!(slab[second], (1, 20));
        assert_eq!(slab.remove(first), Some((0, 10)));

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            slab.insert_with(|idx| {
                assert_eq!(idx, 0);
                panic!("constructor failed");
            });
        }));
        assert!(panicked.is_err());
        // Slot 0 remained vacant and the slab stayed consistent.
        assert_eq!(slab.len(), 1);
        assert!(!slab.contains(0));
        assert_eq!(slab.insert_with(|idx| (idx, 99)), 0);
        assert_eq!(slab[0], (0, 99));
    }

    #[test]
    fn iter_iter_mut_and_partial_drain_drop_remaining_items_once() {
        struct DropCount(usize, Rc<Cell<usize>>);
        impl Drop for DropCount {
            fn drop(&mut self) {
                self.1.set(self.1.get() + 1);
            }
        }

        let drops = Rc::new(Cell::new(0));
        let mut slab = Slab::with_capacity(8);
        let i0 = slab.insert(DropCount(0, Rc::clone(&drops)));
        let i1 = slab.insert(DropCount(1, Rc::clone(&drops)));
        let i2 = slab.insert(DropCount(2, Rc::clone(&drops)));
        let i3 = slab.insert(DropCount(3, Rc::clone(&drops)));
        let cap = slab.capacity();

        assert!(slab.remove(i1).is_some());
        assert_eq!(drops.get(), 1);

        let seen: Vec<(usize, usize)> = slab.iter().map(|(i, v)| (i, v.0)).collect();
        assert_eq!(seen, vec![(i0, 0), (i2, 2), (i3, 3)]);

        for (_, item) in slab.iter_mut() {
            item.0 += 10;
        }
        assert_eq!(slab[i2].0, 12);

        {
            let mut drain = slab.drain();
            assert_eq!(drain.len(), 3);
            let first = drain.next().unwrap();
            assert_eq!((first.0, first.1.0), (i0, 10));
            drop(first);
            assert_eq!(drops.get(), 2);
            // Drop `drain` early: remaining two occupied items must be dropped once.
        }
        assert_eq!(drops.get(), 4);
        assert!(slab.is_empty());
        assert_eq!(slab.capacity(), cap);
        assert_eq!(slab.insert(DropCount(99, Rc::clone(&drops))), 0);
        drop(slab);
        assert_eq!(drops.get(), 5);
    }

    #[test]
    fn clear_drops_occupied_items_and_retains_capacity() {
        let mut slab = Slab::with_capacity(6);
        for v in 0..6 {
            slab.insert(v);
        }
        let cap = slab.capacity();
        slab.clear();
        assert!(slab.is_empty());
        assert_eq!(slab.capacity(), cap);
        assert_eq!(slab.insert(42), 0);
        assert_eq!(slab.len(), 1);
    }

    #[test]
    fn reserve_accounts_for_vacant_slots() {
        let mut slab = Slab::with_capacity(4);
        let cap = slab.capacity();
        for i in 0..4 {
            slab.insert(i);
        }
        slab.remove(1);
        slab.remove(2);
        slab.reserve(2);
        assert_eq!(slab.capacity(), cap);
    }
}
