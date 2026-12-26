// verus: proven
//! Tombstone-free indexed binary min-heap keyed by dense `usize` slot indices.

#[cfg(verus_keep_ghost)]
use super::vec_support::allocated_capacity;
use super::vec_support::{
    vec_as_mut_slice, vec_clear, vec_push_reserved, vec_swap_remove, vec_try_reserve,
    vec_with_capacity,
};
use std::cmp::Ordering;
use std::collections::TryReserveError;
use std::mem::replace;
use std::slice::Iter;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::indexed_heap::{
    appended_leaf, below, changed_key, contents, edge, heap_order, lawful_keys, le, move_down,
    move_up, ordered_without_last, parent, positions_match, repairable, repaired, root_minimum,
    swapped,
};

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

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
/// - Reserve space with [`with_capacity`](Self::with_capacity) or
///   [`reserve_slots`](Self::reserve_slots). Heap operations use the reserved space without growing.
///
/// # Index range and thread safety
///
/// Designed for dense slot indices `0..N` (such as those returned by [`Slab`](super::Slab) or
/// [`IndexPool`](super::IndexPool)). Insertion accepts slots below
/// [`slot_capacity`](Self::slot_capacity). Comparisons must return normally, obey Ord, and stay stable while keys
/// are stored. Plain single-owner structure: all mutations require `&mut self`.
#[derive(Debug)]
pub struct IndexedHeap<K> {
    entries: Vec<(usize, K)>,
    positions: Vec<usize>,
}

impl<K: Clone> Clone for IndexedHeap<K> {
    fn clone(&self) -> (heap: Self)
        ensures
            self.well_formed() ==> heap.well_formed(),
            heap.position_count() == self.position_count(),
            heap.entry_order().len() == self.entry_order().len(),
            heap.view().dom() == self.view().dom(),
            forall|i: int| 0 <= i < self.entry_order().len() ==>
                (#[trigger] heap.entry_order()[i]).0 == self.entry_order()[i].0
                && cloned(self.entry_order()[i].1, heap.entry_order()[i].1),
            self.well_formed() ==> forall|slot: usize| self.view().dom().contains(slot) ==>
                cloned(self.view()[slot], #[trigger] heap.view()[slot]),
    {
        let slots = self.positions.len();
        let len = self.entries.len();
        let reserved = if slots >= len { slots } else { len };
        let mut entries = vec_with_capacity(reserved);
        let mut idx = 0;
        while idx < len
            invariant
                len == self.entries@.len(),
                idx <= len, idx == entries@.len(),
                allocated_capacity(entries) >= reserved,
                reserved >= slots, reserved >= len,
                forall|i: int| 0 <= i < idx ==>
                    (#[trigger] entries@[i]).0 == self.entries@[i].0
                    && cloned(self.entries@[i].1, entries@[i].1),
            decreases len - idx,
        {
            let (slot, key) = &self.entries[idx];
            let key_copy = key.clone();
            vec_push_reserved(&mut entries, (*slot, key_copy));
            idx += 1;
        }
        let heap = Self {
            entries,
            positions: self.positions.clone(),
        };
        assert(heap.positions@ =~= self.positions@);
        assert(heap.view().dom() =~= self.view().dom());
        proof {
            if self.well_formed() {
                assert forall|slot: usize| self.view().dom().contains(slot)
                    implies cloned(self.view()[slot], #[trigger] heap.view()[slot]) by {
                    let index = self.positions@[slot as int];
                    assert(cloned(self.entries@[index as int].1, heap.entries@[index as int].1));
                }
            }
        }
        heap
    }
}

impl<K> Default for IndexedHeap<K> {
    fn default() -> (heap: Self)
        ensures
            heap.well_formed(), heap.entry_order().len() == 0,
            heap.view() == IMap::<usize, K>::empty(), heap.position_count() == 0,
    {
        Self::new()
    }
}

impl<K> IndexedHeap<K> {
    pub closed spec fn view(&self) -> IMap<usize, K> {
        contents(self.entries@, self.positions@, NONE)
    }

    pub closed spec fn entry_order(&self) -> Seq<(usize, K)> {
        self.entries@
    }

    pub closed spec fn position_count(&self) -> nat {
        self.positions@.len()
    }

    pub closed spec fn well_formed(&self) -> bool {
        positions_match(self.entries@, self.positions@, NONE)
            && self.positions@.len() <= usize::MAX
            && self.entries@.len() <= self.positions@.len()
            && allocated_capacity(self.entries) >= self.positions@.len()
    }

    pub proof fn entries_match_bindings(&self)
        requires self.well_formed(),
        ensures
            forall|i: int| 0 <= i < self.entry_order().len() ==> {
                let entry = #[trigger] self.entry_order()[i];
                self.view().dom().contains(entry.0) && self.view()[entry.0] == entry.1
            },
            forall|slot: usize| #[trigger] self.view().dom().contains(slot) ==>
                exists|i: int| 0 <= i < self.entry_order().len() && (#[trigger] self.entry_order()[i]).0 == slot,
            forall|i: int, j: int| 0 <= i < j < self.entry_order().len()
                ==> (#[trigger] self.entry_order()[i]).0 != (#[trigger] self.entry_order()[j]).0,
    {
        let entries = self.entry_order();
        assert forall|slot: usize| #[trigger] self.view().dom().contains(slot)
            implies exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).0 == slot by {
            let index = self.positions@[slot as int] as int;
            assert(entries[index].0 == slot);
        }
        assert forall|i: int, j: int| 0 <= i < j < entries.len()
            implies (#[trigger] entries[i]).0 != (#[trigger] entries[j]).0 by {
            assert(self.positions@[entries[i].0 as int] == i);
            assert(self.positions@[entries[j].0 as int] == j);
        }
    }

    /// Creates an empty heap without preallocating.
    pub fn new() -> (heap: Self)
        ensures heap.well_formed(), heap.entry_order().len() == 0, heap.view() == IMap::<usize, K>::empty(),
            heap.position_count() == 0,
    {
        let heap = Self {
            entries: Vec::new(),
            positions: Vec::new(),
        };
        assert(heap.view() =~= IMap::<usize, K>::empty());
        heap
    }

    /// Creates an empty heap with space preallocated for up to `slot_capacity` entries and slot
    /// indices `0..slot_capacity`.
    pub fn with_capacity(slot_capacity: usize) -> (heap: Self)
        ensures heap.well_formed(), heap.entry_order().len() == 0, heap.view() == IMap::<usize, K>::empty(),
            heap.position_count() == slot_capacity,
    {
        let heap = Self {
            entries: vec_with_capacity(slot_capacity),
            positions: vec![NONE; slot_capacity],
        };
        assert(heap.view() =~= IMap::<usize, K>::empty());
        heap
    }

    /// Returns the number of entries currently in the heap.
    #[inline]
    pub fn len(&self) -> (len: usize)
        ensures len == self.entry_order().len(),
    {
        self.entries.len()
    }

    /// Returns `true` if the heap contains no entries.
    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.entry_order().len() == 0),
    {
        self.entries.is_empty()
    }

    /// Returns the number of heap entries that can be stored.
    #[inline]
    pub fn capacity(&self) -> (capacity: usize)
        ensures capacity == self.position_count(),
    {
        self.positions.len()
    }

    /// Returns the upper bound, exclusive, for slot indices accepted by insertion.
    #[inline]
    pub fn slot_capacity(&self) -> (capacity: usize)
        ensures capacity == self.position_count(),
    {
        self.positions.len()
    }

    /// Reserves space for `slot_capacity` entries in slots `0..slot_capacity`.
    ///
    /// The bounds and contents stay unchanged if reservation fails.
    pub fn reserve_slots(&mut self, slot_capacity: usize) -> (result: Result<(), TryReserveError>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view(),
            final(self).entry_order() == old(self).entry_order(),
            final(self).position_count() == if result.is_ok() {
                if old(self).position_count() < slot_capacity {
                    slot_capacity as nat
                } else {
                    old(self).position_count()
                }
            } else {
                old(self).position_count()
            },
    {
        let current = self.positions.len();
        if slot_capacity <= current {
            return Ok(());
        }
        let entry_count = self.entries.len();
        let entries_reserved = vec_try_reserve(&mut self.entries, slot_capacity - entry_count);
        let Ok(()) = entries_reserved else {
            return entries_reserved;
        };
        let positions_reserved = vec_try_reserve(&mut self.positions, slot_capacity - current);
        let Ok(()) = positions_reserved else {
            return positions_reserved;
        };
        let ghost prior = self.positions@;
        while self.positions.len() < slot_capacity
            invariant
                self.positions@.len() >= current,
                self.positions@.len() <= slot_capacity,
                allocated_capacity(self.positions) >= slot_capacity,
                self.entries@ == old(self).entries@,
                allocated_capacity(self.entries) >= slot_capacity,
                prior == old(self).positions@,
                current == prior.len(),
                forall|s: int| 0 <= s < self.positions@.len() ==> #[trigger] self.positions@[s]
                    == if s < current { prior[s] } else { NONE },
            decreases slot_capacity - self.positions@.len(),
        {
            vec_push_reserved(&mut self.positions, NONE);
        }
        assert(self.well_formed());
        assert(self.view() =~= old(self).view());
        Ok(())
    }

    /// Returns `true` if `slot` is currently in the heap.
    #[inline]
    pub fn contains(&self, slot: usize) -> (contains: bool)
        ensures contains == self.view().dom().contains(slot),
    {
        matches!(self.positions.get(slot), Some(&pos) if pos != NONE)
    }

    /// Returns a reference to the key associated with `slot`, or `None` if `slot` is absent.
    #[inline]
    pub fn get(&self, slot: usize) -> (key: Option<&K>)
        requires self.well_formed(),
        ensures key.is_some() == self.view().dom().contains(slot),
            key matches Some(value) ==> *value == self.view()[slot],
    {
        let pos = *self.positions.get(slot)?;
        if pos == NONE {
            return None;
        }
        Some(&self.entries[pos].1)
    }

    /// Returns the smallest `(slot, &key)` pair without removing it, or `None` if empty.
    #[inline]
    pub fn peek(&self) -> (key: Option<(usize, &K)>)
        ensures
            key.is_none() == (self.entry_order().len() == 0),
            key matches Some((slot, value)) ==> (slot, *value) == self.entry_order()[0],
    {
        let (slot, key) = self.entries.first()?;
        Some((*slot, key))
    }

    /// Removes all entries in `O(len)` time while retaining allocated capacity.
    ///
    /// Clears slot positions before dropping keys so the heap stays empty and consistent if a
    /// key's [`Drop`] implementation panics.
    pub fn clear(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(), final(self).entry_order().len() == 0,
            final(self).position_count() == old(self).position_count(),
            final(self).view() == IMap::<usize, K>::empty(),
    {
        let ghost prior = self.positions@;
        let mut idx = 0;
        while idx < self.entries.len()
            invariant
                self.entries@ == old(self).entries@,
                positions_match(self.entries@, prior, NONE),
                self.positions@.len() == prior.len(),
                idx <= self.entries@.len(),
                forall|s: int| 0 <= s < prior.len() ==> #[trigger] self.positions@[s]
                    == if prior[s] < idx { NONE } else { prior[s] },
            decreases self.entries@.len() - idx,
        {
            let slot = self.entries[idx].0;
            proof { assert(prior[slot as int] == idx); }
            self.positions[slot] = NONE;
            idx += 1;
        }
        assert forall|s: int| 0 <= s < prior.len() implies #[trigger] self.positions@[s] == NONE by {
            if prior[s] != NONE {
                assert(prior[s] < idx);
            }
        }
        vec_clear(&mut self.entries);
        assert(self.view() =~= IMap::<usize, K>::empty());
    }

    /// Iterates over all `(slot, &key)` pairs currently in the heap in arbitrary heap order.
    pub fn iter(&self) -> (iter: IndexedHeapIter<'_, K>)
        ensures
            iter.remaining_pairs().len() == self.entry_order().len(),
            forall|i: int| 0 <= i < self.entry_order().len() ==> {
                let pair = #[trigger] iter.remaining_pairs()[i];
                (pair.0, *pair.1) == self.entry_order()[i]
            },
            iter.inner_decrease().is_some(),
    {
        IndexedHeapIter {
            inner: self.entries.iter(),
        }
    }
}

impl<K: Clone + Ord> IndexedHeap<K> {
    #[verifier::prophetic]
    pub open spec fn clones_preserve_key_order() -> bool {
        forall|a: K, b: K, a_copy: K, b_copy: K|
            #[trigger] cloned(a, a_copy) && #[trigger] cloned(b, b_copy) && Self::key_at_most(a, b)
                ==> Self::key_at_most(a_copy, b_copy)
    }

    pub proof fn cloned_heap_is_ordered(&self, heap: &Self)
        requires
            self.ordered(), Self::clones_preserve_key_order(),
            self.entry_order().len() == heap.entry_order().len(),
            forall|i: int| 0 <= i < self.entry_order().len()
                ==> cloned(self.entry_order()[i].1, (#[trigger] heap.entry_order()[i]).1),
        ensures heap.ordered(),
    {
        let before = self.entry_order();
        let after = heap.entry_order();
        assert forall|i: int| 0 < i < after.len() implies #[trigger] edge(after, i) by {
            let p = parent(i);
            assert(0 <= p < i);
            assert(edge(before, i));
            assert(cloned(before[p].1, after[p].1));
            assert(cloned(before[i].1, after[i].1));
        }
    }
}

impl<K: Ord> IndexedHeap<K> {
    pub open spec fn ordered(&self) -> bool {
        heap_order(self.entry_order())
    }

    pub open spec fn key_at_most(a: K, b: K) -> bool {
        le(a, b)
    }

    pub open spec fn lawful_key_order() -> bool {
        lawful_keys::<K>()
    }

    pub proof fn first_is_minimum(&self)
        requires self.well_formed(), self.ordered(), Self::lawful_key_order(), self.entry_order().len() > 0,
        ensures
            forall|slot: usize| self.view().dom().contains(slot)
                ==> Self::key_at_most(self.entry_order()[0].1, #[trigger] self.view()[slot]),
    {
        assert forall|slot: usize| self.view().dom().contains(slot)
            implies Self::key_at_most(self.entries@[0].1, #[trigger] self.view()[slot]) by {
            let idx = self.positions@[slot as int];
            root_minimum(self.entries@, idx as int);
        }
    }

    /// Inserts `(slot, key)` if `slot` is not already in the heap.
    ///
    /// Returns `Err(key)` without modifying the heap if `slot` is already present or
    /// outside the reserved slot range.
    #[inline]
    pub fn push(&mut self, slot: usize, key: K) -> (result: Result<(), K>)
        requires old(self).well_formed(), old(self).ordered(), Self::lawful_key_order(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            result.is_ok() == (slot < old(self).position_count() && !old(self).view().dom().contains(slot)),
            match result {
                Ok(()) => !old(self).view().dom().contains(slot)
                    && final(self).view() == old(self).view().insert(slot, key),
                Err(refused) => refused == key && *final(self) == *old(self),
            },
    {
        if slot >= self.positions.len() || self.contains(slot) {
            return Err(key);
        }
        self.insert_absent(slot, key);
        Ok(())
    }

    /// Replaces the key for an already-present `slot`, restoring heap order.
    ///
    /// Returns `Ok(previous_key)` if `slot` was present, or `Err(key)` if `slot` is absent.
    #[inline]
    pub fn update(&mut self, slot: usize, key: K) -> (result: Result<K, K>)
        requires old(self).well_formed(), old(self).ordered(), Self::lawful_key_order(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            result.is_ok() == old(self).view().dom().contains(slot),
            match result {
                Ok(previous) => previous == old(self).view()[slot]
                    && final(self).view() == old(self).view().insert(slot, key),
                Err(refused) => refused == key && *final(self) == *old(self),
            },
    {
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
    /// Returns `Ok(Some(previous))` when replacing an existing key or `Ok(None)` when inserting.
    /// Returns `Err(key)` without modifying the heap if the slot is outside the reserved range.
    #[inline]
    pub fn set(&mut self, slot: usize, key: K) -> (result: Result<Option<K>, K>)
        requires old(self).well_formed(), old(self).ordered(), Self::lawful_key_order(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            result.is_ok() == (slot < old(self).position_count()),
            match result {
                Ok(previous) => previous.is_some() == old(self).view().dom().contains(slot)
                    && (previous matches Some(value) ==> value == old(self).view()[slot])
                    && final(self).view() == old(self).view().insert(slot, key),
                Err(refused) => refused == key && *final(self) == *old(self),
            },
    {
        match self.positions.get(slot) {
            Some(&idx) if idx != NONE => return Ok(Some(self.replace_at(idx, key))),
            _ => {},
        }
        if slot >= self.positions.len() {
            return Err(key);
        }
        self.insert_absent(slot, key);
        Ok(None)
    }

    /// Removes and returns the minimum `(slot, key)` pair, or `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> (removed: Option<(usize, K)>)
        requires old(self).well_formed(), old(self).ordered(), Self::lawful_key_order(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            match removed {
                Some((slot, key)) => (slot, key) == old(self).entry_order()[0]
                    && old(self).entry_order().len() > 0
                    && final(self).view() == old(self).view().remove(slot)
                    && forall|s: usize| old(self).view().dom().contains(s)
                        ==> Self::key_at_most(key, #[trigger] old(self).view()[s]),
                None => old(self).entry_order().len() == 0 && *final(self) == *old(self),
            },
    {
        if self.entries.is_empty() {
            return None;
        }
        proof { self.first_is_minimum(); }
        Some(self.remove_at(0))
    }

    /// Removes `slot` from the heap and returns its key, or `None` if `slot` is absent.
    #[inline]
    pub fn remove(&mut self, slot: usize) -> (removed: Option<K>)
        requires old(self).well_formed(), old(self).ordered(), Self::lawful_key_order(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            removed.is_some() == old(self).view().dom().contains(slot),
            match removed {
                Some(key) => key == old(self).view()[slot]
                    && final(self).view() == old(self).view().remove(slot),
                None => *final(self) == *old(self),
            },
    {
        let idx = *self.positions.get(slot)?;
        if idx == NONE {
            return None;
        }
        Some(self.remove_at(idx).1)
    }

    #[inline]
    fn insert_absent(&mut self, slot: usize, key: K)
        requires
            old(self).well_formed(), old(self).ordered(), lawful_keys::<K>(),
            !old(self).view().dom().contains(slot),
            slot < old(self).position_count(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            final(self).view() == old(self).view().insert(slot, key),
    {
        let ghost prior = self.entries@;
        let idx = self.entries.len();
        proof { assert(idx < self.positions@.len()) by {
            super::verus::indexed_heap::entry_room(prior, self.positions@, NONE);
        } }
        vec_push_reserved(&mut self.entries, (slot, key));
        self.positions[slot] = idx;
        proof {
            assert(self.well_formed());
            assert(self.view() =~= old(self).view().insert(slot, key));
            appended_leaf(prior, (slot, key));
        }
        let _end = self.sift_up(idx);
        proof { repaired(self.entries@, _end as int); }
    }

    #[inline]
    fn replace_at(&mut self, idx: usize, key: K) -> (previous: K)
        requires
            old(self).well_formed(), old(self).ordered(), lawful_keys::<K>(),
            idx < old(self).entries@.len(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            previous == old(self).entries@[idx as int].1,
            final(self).view() == old(self).view().insert(old(self).entries@[idx as int].0, key),
    {
        let ghost prior = self.entries@;
        let entries = vec_as_mut_slice(&mut self.entries);
        let previous = replace(&mut entries[idx].1, key);
        proof {
            assert(self.well_formed());
            assert(self.view() =~= old(self).view().insert(prior[idx as int].0, key));
            changed_key(prior, self.entries@, idx as int);
        }
        match self.entries[idx].1.cmp(&previous) {
            Ordering::Less => {
                let _end = self.sift_up(idx);
                proof { repaired(self.entries@, _end as int); }
            }
            Ordering::Greater => {
                self.sift_down(idx);
            }
            Ordering::Equal => {
                proof { repaired(self.entries@, idx as int); }
            }
        }
        previous
    }

    #[inline]
    fn remove_at(&mut self, idx: usize) -> (removed: (usize, K))
        requires
            old(self).well_formed(), old(self).ordered(), lawful_keys::<K>(),
            idx < old(self).entries@.len(),
        ensures
            final(self).well_formed(), final(self).ordered(),
            final(self).position_count() == old(self).position_count(),
            removed == old(self).entries@[idx as int],
            final(self).view() == old(self).view().remove(removed.0),
    {
        let ghost entries = self.entries@;
        let ghost positions = self.positions@;
        let ghost prior = self.view();
        let removed = vec_swap_remove(&mut self.entries, idx);
        self.positions[removed.0] = NONE;
        if idx < self.entries.len() {
            let moved_slot = self.entries[idx].0;
            proof { assert(positions[moved_slot as int] == entries.len() - 1); }
            self.positions[moved_slot] = idx;
            proof {
                assert(self.well_formed());
                assert(self.view() =~= prior.remove(removed.0));
                changed_key(entries, self.entries@, idx as int);
            }
            let after_up = self.sift_up(idx);
            if after_up == idx {
                self.sift_down(idx);
            } else {
                proof { repaired(self.entries@, after_up as int); }
            }
        } else {
            proof {
                assert(self.entries@ =~= entries.drop_last());
                ordered_without_last(entries);
                assert(self.well_formed());
                assert(self.view() =~= prior.remove(removed.0));
            }
        }
        removed
    }

    #[inline]
    fn swap_entries(&mut self, first: usize, second: usize)
        requires
            old(self).well_formed(),
            first < old(self).entries@.len(),
            second < old(self).entries@.len(),
            first != second,
        ensures
            final(self).well_formed(),
            final(self).position_count() == old(self).position_count(),
            final(self).view() == old(self).view(),
            final(self).entries@ == swapped(old(self).entries@, first as int, second as int),
    {
        let ghost entries = self.entries@;
        let ghost positions = self.positions@;
        vec_as_mut_slice(&mut self.entries).swap(first, second);
        self.positions[self.entries[first].0] = first;
        self.positions[self.entries[second].0] = second;
        proof {
            assert(self.entries@ =~= swapped(entries, first as int, second as int));
            assert(contents(entries, positions, NONE) =~= self.view());
        }
    }

    #[inline]
    fn sift_up(&mut self, mut idx: usize) -> (end: usize)
        requires
            old(self).well_formed(),
            lawful_keys::<K>(),
            repairable(old(self).entries@, idx as int),
        ensures
            final(self).well_formed(),
            final(self).position_count() == old(self).position_count(),
            final(self).view() == old(self).view(),
            end <= idx,
            repairable(final(self).entries@, end as int),
            end == 0 || edge(final(self).entries@, end as int),
            end < idx || below(old(self).entries@, idx as int)
                ==> below(final(self).entries@, end as int),
    {
        let ghost start = idx;
        let ghost initial = self.entries@;
        let ghost model = self.view();
        let ghost slots = self.position_count();
        while idx > 0
            invariant
                self.well_formed(),
                lawful_keys::<K>(),
                self.view() == model,
                self.position_count() == slots,
                idx <= start,
                repairable(self.entries@, idx as int),
                idx < start || below(initial, start as int) ==> below(self.entries@, idx as int),
            ensures
                self.well_formed(),
                self.view() == model,
                self.position_count() == slots,
                idx <= start,
                repairable(self.entries@, idx as int),
                idx == 0 || edge(self.entries@, idx as int),
                idx < start || below(initial, start as int) ==> below(self.entries@, idx as int),
            decreases idx,
        {
            let parent = (idx - 1) >> 1;
            proof {
                let previous = (idx - 1) as usize;
                assert((previous >> 1) == previous / 2) by (bit_vector);
            }
            if self.entries[idx].1 < self.entries[parent].1 {
                proof { move_up(self.entries@, idx as int); }
                self.swap_entries(idx, parent);
                idx = parent;
            } else {
                break;
            }
        }
        idx
    }

    #[inline]
    fn sift_down(&mut self, mut idx: usize)
        requires
            old(self).well_formed(),
            lawful_keys::<K>(),
            repairable(old(self).entries@, idx as int),
            idx == 0 || edge(old(self).entries@, idx as int),
        ensures
            final(self).well_formed(),
            final(self).position_count() == old(self).position_count(),
            final(self).view() == old(self).view(),
            final(self).ordered(),
    {
        let len = self.entries.len();
        let ghost model = self.view();
        let ghost slots = self.position_count();
        loop
            invariant
                self.well_formed(),
                lawful_keys::<K>(),
                self.view() == model,
                self.position_count() == slots,
                self.entries@.len() == len,
                repairable(self.entries@, idx as int),
                idx == 0 || edge(self.entries@, idx as int),
            ensures
                self.well_formed(),
                self.view() == model,
                self.position_count() == slots,
                self.ordered(),
            decreases len - idx,
        {
            if idx >= len / 2 {
                proof {
                    assert(below(self.entries@, idx as int));
                    repaired(self.entries@, idx as int);
                }
                break;
            }
            let left = idx * 2 + 1;
            let right = left + 1;
            let smallest = if right < len && self.entries[right].1 < self.entries[left].1 {
                right
            } else {
                left
            };
            proof {
                assert forall|i: int| 0 < i < len && parent(i) == idx
                    implies le(self.entries@[smallest as int].1, #[trigger] self.entries@[i].1) by {
                    assert(i == left || i == right);
                }
            }
            if self.entries[smallest].1 < self.entries[idx].1 {
                proof { move_down(self.entries@, idx as int, smallest as int); }
                self.swap_entries(idx, smallest);
                idx = smallest;
            } else {
                proof {
                    assert(below(self.entries@, idx as int));
                    repaired(self.entries@, idx as int);
                }
                break;
            }
        }
    }
}

/// Iterator over `(slot, &K)` entries in an [`IndexedHeap`] in arbitrary heap order.
pub struct IndexedHeapIter<'a, K> {
    inner: Iter<'a, (usize, K)>,
}

impl<'a, K> IndexedHeapIter<'a, K> {
    #[verifier::prophetic]
    pub closed spec fn inner_remaining(&self) -> Seq<&'a (usize, K)> {
        self.inner.remaining()
    }

    #[verifier::prophetic]
    pub closed spec fn remaining_pairs(&self) -> Seq<(usize, &'a K)> {
        self.inner_remaining().map_values(|pair: &'a (usize, K)| (pair.0, &pair.1))
    }

    pub closed spec fn inner_decrease(&self) -> Option<nat> {
        self.inner.decrease()
    }
}

impl<'a, K> Iterator for IndexedHeapIter<'a, K> {
    type Item = (usize, &'a K);

    fn next(&mut self) -> Option<Self::Item> {
        let ghost before = self.inner.remaining();
        let next = self.inner.next();
        proof {
            if before.len() > 0 {
                assert(before.map_values(|pair: &'a (usize, K)| (pair.0, &pair.1)).drop_first()
                    =~= self.remaining_pairs());
                assert(Seq::new(before.len(), |i: int| true).drop_first() =~= Seq::new(self.inner_remaining().len(), |i: int| true));
            }
        }
        let (slot, key) = next?;
        Some((*slot, key))
    }

    fn size_hint(&self) -> (hint: (usize, Option<usize>))
        ensures hint.0 == self.remaining_pairs().len(), hint.1 == Some(hint.0),
    {
        let remaining = self.inner.len();
        (remaining, Some(remaining))
    }
}

impl<K> ExactSizeIterator for IndexedHeapIter<'_, K> {
    #[inline]
    fn len(&self) -> (len: usize)
        ensures len == self.remaining_pairs().len(),
    {
        self.inner.len()
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/indexed_heap.rs"]
mod tests;
