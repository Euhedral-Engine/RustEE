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
mod tests {
    use super::*;
    use std::cmp::Reverse;
    use std::collections::BTreeMap;
    use std::collections::btree_map::Entry;
    use std::fmt::Debug;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn assert_invariants<K: Ord + Debug>(heap: &IndexedHeap<K>) {
        for (idx, (slot, key)) in heap.entries.iter().enumerate() {
            assert_eq!(
                heap.positions[*slot], idx,
                "position mismatch for slot {slot}"
            );
            if idx > 0 {
                let parent = (idx - 1) >> 1;
                assert!(
                    heap.entries[parent].1 <= *key,
                    "heap order violated between parent {parent} and child {idx}"
                );
            }
        }
        let present = heap.positions.iter().filter(|&&pos| pos != NONE).count();
        assert_eq!(present, heap.entries.len());
    }

    #[test]
    fn empty_heap_behaves_cleanly() {
        let mut heap = IndexedHeap::<u64>::new();
        assert!(heap.is_empty());
        assert_eq!(heap.len(), 0);
        assert_eq!(heap.peek(), None);
        assert_eq!(heap.pop(), None);
        assert_eq!(heap.remove(0), None);
        assert_eq!(heap.remove(usize::MAX), None);
        assert_eq!(heap.get(0), None);
        assert_eq!(heap.get(usize::MAX), None);
        assert!(!heap.contains(0));
        assert!(!heap.contains(usize::MAX));
        assert_eq!(heap.update(0, 10), Err(10));
        heap.clear();
        assert!(heap.is_empty());
    }

    #[test]
    fn push_refuses_duplicate_slot_and_returns_key() {
        let mut heap = IndexedHeap::with_capacity(4);
        assert_eq!(heap.push(2, 50), Ok(()));
        assert_eq!(heap.push(2, 10), Err(10));
        assert_eq!(heap.get(2), Some(&50));
        assert_eq!(heap.len(), 1);
        assert_invariants(&heap);
    }

    #[test]
    fn update_and_set_adjust_key_in_both_directions() {
        let mut heap = IndexedHeap::with_capacity(8);
        assert_eq!(heap.set(0, 30), None);
        assert_eq!(heap.set(1, 20), None);
        assert_eq!(heap.set(2, 10), None);
        assert_eq!(heap.peek(), Some((2, &10)));

        // Decrease key of slot 0 below current min.
        assert_eq!(heap.update(0, 5), Ok(30));
        assert_eq!(heap.peek(), Some((0, &5)));
        assert_invariants(&heap);

        // Increase key of slot 0 above all others.
        assert_eq!(heap.set(0, 40), Some(5));
        assert_eq!(heap.peek(), Some((2, &10)));
        assert_invariants(&heap);

        // Equal key replacement is a clean no-op on order.
        assert_eq!(heap.update(1, 20), Ok(20));
        assert_invariants(&heap);

        // Absent slot update returns Err(key) without inserting.
        assert_eq!(heap.update(7, 1), Err(1));
        assert!(!heap.contains(7));
        assert_invariants(&heap);
    }

    #[test]
    fn remove_middle_root_and_last_preserves_heap_order() {
        let mut heap = IndexedHeap::with_capacity(16);
        let keys = [50, 10, 40, 20, 30, 5, 25, 15];
        for (slot, &key) in keys.iter().enumerate() {
            assert_eq!(heap.push(slot, key), Ok(()));
            assert_invariants(&heap);
        }

        // Remove root, middle, and tail slots.
        assert_eq!(heap.remove(5), Some(5));
        assert_invariants(&heap);
        assert_eq!(heap.remove(3), Some(20));
        assert_invariants(&heap);
        assert_eq!(heap.remove(7), Some(15));
        assert_invariants(&heap);
        assert_eq!(heap.remove(3), None);

        let mut popped = Vec::new();
        while let Some((slot, key)) = heap.pop() {
            popped.push((slot, key));
            assert_invariants(&heap);
        }
        assert_eq!(popped, vec![(1, 10), (6, 25), (4, 30), (2, 40), (0, 50)]);
    }

    #[test]
    fn reverse_keys_provide_max_heap_order() {
        let mut heap = IndexedHeap::with_capacity(4);
        assert_eq!(heap.push(0, Reverse(10u32)), Ok(()));
        assert_eq!(heap.push(1, Reverse(50u32)), Ok(()));
        assert_eq!(heap.push(2, Reverse(30u32)), Ok(()));
        assert_eq!(heap.update(0, Reverse(60u32)), Ok(Reverse(10u32)));
        assert_eq!(heap.pop(), Some((0, Reverse(60u32))));
        assert_eq!(heap.pop(), Some((1, Reverse(50u32))));
        assert_eq!(heap.pop(), Some((2, Reverse(30u32))));
    }

    #[test]
    fn clear_resets_only_active_slots_and_preserves_capacity() {
        let mut heap = IndexedHeap::with_capacity(16);
        for slot in [0, 3, 7, 15] {
            assert_eq!(heap.push(slot, 100 - slot as u64), Ok(()));
        }
        let entries_cap = heap.capacity();
        let slots_cap = heap.slot_capacity();
        heap.clear();
        assert!(heap.is_empty());
        assert_eq!(heap.capacity(), entries_cap);
        assert_eq!(heap.slot_capacity(), slots_cap);
        for slot in 0..16 {
            assert!(!heap.contains(slot));
        }
        // Re-inserting all slots within capacity allocates nothing.
        for slot in 0..16 {
            assert_eq!(heap.push(slot, slot as u64), Ok(()));
        }
        assert_eq!(heap.capacity(), entries_cap);
        assert_eq!(heap.slot_capacity(), slots_cap);
        assert_invariants(&heap);
    }

    #[test]
    fn model_matches_btree_across_deterministic_churn() {
        let mut heap = IndexedHeap::with_capacity(32);
        let mut model = BTreeMap::<usize, u64>::new();
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let next_rand = |s: &mut u64| -> u64 {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s
        };

        let steps = if cfg!(miri) { 120 } else { 2000 };
        for _ in 0..steps {
            let op = next_rand(&mut state) % 5;
            let slot = (next_rand(&mut state) % 32) as usize;
            let key = next_rand(&mut state) % 50;
            match op {
                0 => {
                    let expected = model.insert(slot, key);
                    assert_eq!(heap.set(slot, key), expected);
                }
                1 => {
                    if let Entry::Vacant(entry) = model.entry(slot) {
                        entry.insert(key);
                        assert_eq!(heap.push(slot, key), Ok(()));
                    } else {
                        assert_eq!(heap.push(slot, key), Err(key));
                    }
                }
                2 => {
                    if let Some(prev) = model.get_mut(&slot) {
                        let old = replace(prev, key);
                        assert_eq!(heap.update(slot, key), Ok(old));
                    } else {
                        assert_eq!(heap.update(slot, key), Err(key));
                    }
                }
                3 => {
                    assert_eq!(heap.remove(slot), model.remove(&slot));
                }
                _ => {
                    if let Some((popped_slot, popped_key)) = heap.pop() {
                        let min_key = *model.values().min().unwrap();
                        assert_eq!(popped_key, min_key);
                        assert_eq!(model.remove(&popped_slot), Some(popped_key));
                    } else {
                        assert!(model.is_empty());
                    }
                }
            }
            assert_eq!(heap.len(), model.len());
            assert_eq!(heap.contains(slot), model.contains_key(&slot));
            assert_eq!(heap.get(slot), model.get(&slot));
            if let Some((_, min_key)) = heap.peek() {
                assert_eq!(min_key, model.values().min().unwrap());
            } else {
                assert!(model.is_empty());
            }
            assert_invariants(&heap);
        }
    }

    #[test]
    #[should_panic(expected = "sentinel")]
    fn push_rejects_sentinel_slot_index() {
        let mut heap = IndexedHeap::new();
        let _ = heap.push(usize::MAX, 1u32);
    }

    #[test]
    #[should_panic(expected = "sentinel")]
    fn set_rejects_sentinel_slot_index() {
        let mut heap = IndexedHeap::new();
        let _ = heap.set(usize::MAX, 1u32);
    }

    #[test]
    fn clear_is_panic_safe_when_key_drop_panics() {
        #[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
        struct PanicOnDropKey {
            value: u64,
            panic_on_drop: bool,
        }

        impl Drop for PanicOnDropKey {
            fn drop(&mut self) {
                if self.panic_on_drop {
                    panic!("key drop panicked");
                }
            }
        }

        let mut heap = IndexedHeap::with_capacity(8);
        assert_eq!(
            heap.push(
                0,
                PanicOnDropKey {
                    value: 10,
                    panic_on_drop: true,
                }
            ),
            Ok(())
        );
        assert_eq!(
            heap.push(
                1,
                PanicOnDropKey {
                    value: 20,
                    panic_on_drop: false,
                }
            ),
            Ok(())
        );
        assert_eq!(
            heap.push(
                2,
                PanicOnDropKey {
                    value: 30,
                    panic_on_drop: false,
                }
            ),
            Ok(())
        );

        let result = catch_unwind(AssertUnwindSafe(|| {
            heap.clear();
        }));
        assert!(result.is_err());

        assert!(heap.is_empty());
        assert_eq!(heap.len(), 0);
        assert_eq!(heap.peek(), None);
        for slot in [0, 1, 2] {
            assert!(!heap.contains(slot));
            assert_eq!(heap.get(slot), None);
        }
        assert_invariants(&heap);

        // Heap remains reusable after catching the unwind.
        assert_eq!(
            heap.push(
                1,
                PanicOnDropKey {
                    value: 50,
                    panic_on_drop: false,
                }
            ),
            Ok(())
        );
        assert_eq!(
            heap.push(
                0,
                PanicOnDropKey {
                    value: 5,
                    panic_on_drop: false,
                }
            ),
            Ok(())
        );
        assert_eq!(heap.pop().map(|(s, k)| (s, k.value)), Some((0, 5)));
        assert_eq!(heap.pop().map(|(s, k)| (s, k.value)), Some((1, 50)));
        assert!(heap.is_empty());
        assert_invariants(&heap);
    }
}
