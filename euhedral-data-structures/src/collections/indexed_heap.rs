//! Tombstone-free indexed binary min-heap keyed by dense `usize` slot indices.

use std::cmp::Ordering;
use std::mem::replace;
use std::slice::Iter;

/// Sentinel stored in `positions` for a slot that is not currently in the heap.
const NONE: usize = usize::MAX;

/// A binary min-heap associating dense `usize` slot indices with keys `K: Ord`, with no tombstones.
///
/// Each slot index may appear in the heap at most once. The heap maintains an internal position
/// table indexed by slot so [`remove`](Self::remove), [`update`](Self::update), [`set`](Self::set),
/// [`contains`](Self::contains), and [`get`](Self::get) operate directly by slot index without
/// external position callbacks.
///
/// # Max-heap usage
///
/// Wrap keys in [`std::cmp::Reverse`] for max-heap ordering:
///
/// ```
/// use std::cmp::Reverse;
/// use euhedral_data_structures::collections::IndexedHeap;
///
/// let mut max_heap = IndexedHeap::with_capacity(4);
/// assert_eq!(max_heap.push(0, Reverse(10)), Ok(()));
/// assert_eq!(max_heap.push(1, Reverse(30)), Ok(()));
/// assert_eq!(max_heap.push(2, Reverse(20)), Ok(()));
/// assert_eq!(max_heap.pop(), Some((1, Reverse(30))));
/// assert_eq!(max_heap.pop(), Some((2, Reverse(20))));
/// assert_eq!(max_heap.pop(), Some((0, Reverse(10))));
/// ```
///
/// # Complexity and allocation
///
/// - [`peek`](Self::peek), [`contains`](Self::contains), [`get`](Self::get), [`len`](Self::len),
///   [`is_empty`](Self::is_empty): `O(1)`.
/// - [`push`](Self::push), [`pop`](Self::pop), [`remove`](Self::remove),
///   [`update`](Self::update), [`set`](Self::set): `O(log n)`.
/// - [`clear`](Self::clear): `O(len)` (resets only active slots, not the full slot table).
/// - Preallocating with [`with_capacity`](Self::with_capacity) performs zero heap allocations for
///   all operations whose slot indices remain below `slot_capacity`.
///
/// # Index range and thread safety
///
/// Designed for dense slot indices `0..N` (such as those returned by [`Slab`](super::Slab) or
/// [`IndexPool`](super::IndexPool)); the internal position table grows to `max_slot + 1`.
/// `usize::MAX` is reserved as an internal sentinel and rejected by [`push`](Self::push) and
/// [`set`](Self::set). Plain single-owner structure: all mutations require `&mut self`.
#[derive(Clone, Debug)]
pub struct IndexedHeap<K> {
    entries: Vec<(usize, K)>,
    positions: Vec<usize>,
}

impl<K> Default for IndexedHeap<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> IndexedHeap<K> {
    /// Creates an empty heap without preallocating.
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            positions: Vec::new(),
        }
    }

    /// Creates an empty heap with space preallocated for up to `slot_capacity` entries and slot
    /// indices `0..slot_capacity`.
    pub fn with_capacity(slot_capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(slot_capacity),
            positions: Vec::with_capacity(slot_capacity),
        }
    }

    /// Returns the number of entries currently in the heap.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` if the heap contains no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of heap entries that can be stored without reallocating the heap array.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.entries.capacity()
    }

    /// Returns the slot index capacity of the internal position table before reallocation.
    #[inline]
    pub fn slot_capacity(&self) -> usize {
        self.positions.capacity()
    }

    /// Returns `true` if `slot` is currently in the heap.
    #[inline]
    pub fn contains(&self, slot: usize) -> bool {
        self.positions.get(slot).is_some_and(|&pos| pos != NONE)
    }

    /// Returns a reference to the key associated with `slot`, or `None` if `slot` is absent.
    #[inline]
    pub fn get(&self, slot: usize) -> Option<&K> {
        let pos = *self.positions.get(slot)?;
        if pos == NONE {
            return None;
        }
        Some(&self.entries[pos].1)
    }

    /// Returns the smallest `(slot, &key)` pair without removing it, or `None` if empty.
    #[inline]
    pub fn peek(&self) -> Option<(usize, &K)> {
        self.entries.first().map(|(slot, key)| (*slot, key))
    }

    /// Removes all entries in `O(len)` time while retaining allocated capacity.
    ///
    /// Clears slot positions before dropping keys so the heap stays empty and consistent if a
    /// key's [`Drop`] implementation panics.
    pub fn clear(&mut self) {
        for &(slot, _) in &self.entries {
            self.positions[slot] = NONE;
        }
        self.entries.clear();
    }

    /// Iterates over all `(slot, &key)` pairs currently in the heap in arbitrary heap order.
    pub fn iter(&self) -> IndexedHeapIter<'_, K> {
        IndexedHeapIter {
            inner: self.entries.iter(),
        }
    }
}

impl<K: Ord> IndexedHeap<K> {
    /// Inserts `(slot, key)` if `slot` is not already in the heap.
    ///
    /// Returns `Err(key)` without modifying the heap if `slot` is already present.
    ///
    /// # Panics
    ///
    /// Panics if `slot == usize::MAX` (reserved sentinel) or if growing the position table exceeds
    /// allocation limits.
    #[inline]
    pub fn push(&mut self, slot: usize, key: K) -> Result<(), K> {
        assert!(
            slot != NONE,
            "slot index {slot} equals the internal sentinel (usize::MAX)"
        );
        if self.contains(slot) {
            return Err(key);
        }
        self.insert_absent(slot, key);
        Ok(())
    }

    /// Replaces the key for an already-present `slot`, restoring heap order.
    ///
    /// Returns `Ok(previous_key)` if `slot` was present, or `Err(key)` if `slot` is absent.
    #[inline]
    pub fn update(&mut self, slot: usize, key: K) -> Result<K, K> {
        let Some(&idx) = self.positions.get(slot) else {
            return Err(key);
        };
        if idx == NONE {
            return Err(key);
        }
        Ok(self.replace_at(idx, key))
    }

    /// Inserts `(slot, key)` if absent, or replaces its key if already present.
    ///
    /// Returns the previous key if `slot` was already in the heap, or `None` if it was newly
    /// inserted.
    ///
    /// # Panics
    ///
    /// Panics if `slot == usize::MAX` (reserved sentinel) or if growing the position table exceeds
    /// allocation limits.
    #[inline]
    pub fn set(&mut self, slot: usize, key: K) -> Option<K> {
        assert!(
            slot != NONE,
            "slot index {slot} equals the internal sentinel (usize::MAX)"
        );
        if let Some(&idx) = self.positions.get(slot)
            && idx != NONE
        {
            return Some(self.replace_at(idx, key));
        }
        self.insert_absent(slot, key);
        None
    }

    /// Removes and returns the minimum `(slot, key)` pair, or `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<(usize, K)> {
        if self.entries.is_empty() {
            return None;
        }
        Some(self.remove_at(0))
    }

    /// Removes `slot` from the heap and returns its key, or `None` if `slot` is absent.
    #[inline]
    pub fn remove(&mut self, slot: usize) -> Option<K> {
        let idx = *self.positions.get(slot)?;
        if idx == NONE {
            return None;
        }
        Some(self.remove_at(idx).1)
    }

    #[inline]
    fn insert_absent(&mut self, slot: usize, key: K) {
        if slot >= self.positions.len() {
            self.positions.resize(slot + 1, NONE);
        }
        let idx = self.entries.len();
        self.entries.push((slot, key));
        self.positions[slot] = idx;
        self.sift_up(idx);
    }

    #[inline]
    fn replace_at(&mut self, idx: usize, key: K) -> K {
        let old = replace(&mut self.entries[idx].1, key);
        match self.entries[idx].1.cmp(&old) {
            Ordering::Less => {
                self.sift_up(idx);
            }
            Ordering::Greater => {
                self.sift_down(idx);
            }
            Ordering::Equal => {}
        }
        old
    }

    #[inline]
    fn remove_at(&mut self, idx: usize) -> (usize, K) {
        let removed = self.entries.swap_remove(idx);
        self.positions[removed.0] = NONE;
        if idx < self.entries.len() {
            let moved_slot = self.entries[idx].0;
            self.positions[moved_slot] = idx;
            let after_up = self.sift_up(idx);
            if after_up == idx {
                self.sift_down(idx);
            }
        }
        removed
    }

    #[inline]
    fn sift_up(&mut self, mut idx: usize) -> usize {
        while idx > 0 {
            let parent = (idx - 1) >> 1;
            if self.entries[idx].1 < self.entries[parent].1 {
                self.entries.swap(idx, parent);
                self.positions[self.entries[idx].0] = idx;
                self.positions[self.entries[parent].0] = parent;
                idx = parent;
            } else {
                break;
            }
        }
        idx
    }

    #[inline]
    fn sift_down(&mut self, mut idx: usize) {
        let len = self.entries.len();
        loop {
            let left = (idx << 1) + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let smallest = if right < len && self.entries[right].1 < self.entries[left].1 {
                right
            } else {
                left
            };
            if self.entries[smallest].1 < self.entries[idx].1 {
                self.entries.swap(idx, smallest);
                self.positions[self.entries[idx].0] = idx;
                self.positions[self.entries[smallest].0] = smallest;
                idx = smallest;
            } else {
                break;
            }
        }
    }
}

/// Iterator over `(slot, &K)` entries in an [`IndexedHeap`] in arbitrary heap order.
pub struct IndexedHeapIter<'a, K> {
    inner: Iter<'a, (usize, K)>,
}

impl<'a, K> Iterator for IndexedHeapIter<'a, K> {
    type Item = (usize, &'a K);

    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next().map(|(slot, key)| (*slot, key))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<K> ExactSizeIterator for IndexedHeapIter<'_, K> {}

#[cfg(test)]
#[path = "../../tests/unit/collections/indexed_heap.rs"]
mod tests;
