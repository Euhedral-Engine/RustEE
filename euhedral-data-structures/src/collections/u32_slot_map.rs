//! Fixed power-of-two capacity open-addressing `u32 -> usize` hash map with tombstone-free
//! backward-shift deletion.

use std::error::Error;
use std::fmt;
use std::iter::FusedIterator;
use std::mem::size_of;
use std::slice::Iter;

use euhedral_hashing::hasher_api::mix32;

/// One table entry storing a `(u32, usize)` pair with an explicit occupancy flag so the full
/// `u32` key domain and full `usize` value domain are valid without reserved sentinels.
#[derive(Clone, Copy, Debug)]
struct Slot {
    value: usize,
    key: u32,
    occupied: bool,
}

const EMPTY_SLOT: Slot = Slot {
    value: 0,
    key: 0,
    occupied: false,
};

/// Largest power-of-two slot table supported on this target.
///
/// Bounded by both Rust's allocation limit (`isize::MAX` bytes) and the 32-bit output range of
/// [`mix32`] so every bucket index bit receives mixed entropy.
const fn max_supported_table_capacity() -> usize {
    let max_by_layout = (isize::MAX as usize) / size_of::<Slot>();
    let layout_pow2 = 1usize << (usize::BITS - 1 - max_by_layout.leading_zeros());
    if usize::BITS > 32 {
        let hash_cap = 1usize << 32;
        if layout_pow2 < hash_cap {
            layout_pow2
        } else {
            hash_cap
        }
    } else {
        layout_pow2
    }
}

/// Error returned when [`U32SlotMap::with_max_entries`] receives an invalid entry limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotMapCapacityError {
    /// `max_entries` was zero.
    Zero,
    /// `max_entries` exceeded [`U32SlotMap::MAX_ENTRIES`].
    TooLarge {
        /// The rejected `max_entries` value.
        requested: usize,
        /// The largest `max_entries` supported on this target.
        max: usize,
    },
}

impl fmt::Display for SlotMapCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Zero => write!(f, "U32SlotMap max_entries must be at least 1, got 0"),
            Self::TooLarge { requested, max } => {
                write!(
                    f,
                    "U32SlotMap max_entries {requested} exceeds maximum {max}"
                )
            }
        }
    }
}

impl Error for SlotMapCapacityError {}

/// Refusal returned by [`U32SlotMap::insert`] when inserting a new key would exceed
/// [`U32SlotMap::max_entries`].
///
/// The map is left unchanged when this error is returned. Updating an already-present key
/// succeeds even when `len() == max_entries()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotMapFull;

impl fmt::Display for SlotMapFull {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "U32SlotMap is at its maximum entry capacity")
    }
}

impl Error for SlotMapFull {}

/// Fixed power-of-two capacity open-addressing `u32 -> usize` hash map with bitmask indexing and
/// tombstone-free backward-shift deletion.
///
/// Preallocates a single `Box<[Slot]>` sized to `(2 * max_entries).next_power_of_two()` at
/// construction so the load factor never exceeds `50%` and at least half the table remains vacant.
/// Keys are hashed with [`euhedral_hashing::hasher_api::mix32`] (the 32-bit `XXH32` avalanche
/// finalizer) and masked to the power-of-two table size. All keys in `0..=u32::MAX` and all values
/// in `0..=usize::MAX` are supported without reserved sentinels.
///
/// Removals restore contiguous linear-probe chains by shifting displaced successors backward
/// (Knuth Algorithm R) instead of leaving tombstones, so probe chains do not degrade under
/// long-lived insert/remove churn and steady-state operations perform zero heap allocations.
///
/// # Complexity and allocation
///
/// - [`get`](Self::get), [`contains_key`](Self::contains_key), [`insert`](Self::insert),
///   [`remove`](Self::remove): expected `O(1)` with bitmask indexing (`hash & mask`).
/// - [`len`](Self::len), [`is_empty`](Self::is_empty), [`max_entries`](Self::max_entries),
///   [`table_capacity`](Self::table_capacity): `O(1)`.
/// - [`clear`](Self::clear), [`iter`](Self::iter): `O(table_capacity)` (`clear` is `O(1)` when
///   already empty).
/// - Zero heap allocations after construction.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Clone)]
pub struct U32SlotMap {
    slots: Box<[Slot]>,
    mask: usize,
    max_entries: usize,
    len: usize,
}

impl U32SlotMap {
    /// Maximum `max_entries` supported by [`with_max_entries`](Self::with_max_entries) on this
    /// target.
    pub const MAX_ENTRIES: usize = max_supported_table_capacity() / 2;

    /// Allocates an empty map capped at `max_entries` live entries.
    ///
    /// The internal slot table is sized to `(2 * max_entries).next_power_of_two()`, structurally
    /// keeping the load factor at or below `50%` and guaranteeing at least one empty slot for
    /// linear probing.
    ///
    /// # Errors
    ///
    /// Returns [`SlotMapCapacityError::Zero`] if `max_entries == 0`, or
    /// [`SlotMapCapacityError::TooLarge`] if `max_entries > Self::MAX_ENTRIES`.
    pub fn with_max_entries(max_entries: usize) -> Result<Self, SlotMapCapacityError> {
        if max_entries == 0 {
            return Err(SlotMapCapacityError::Zero);
        }
        if max_entries > Self::MAX_ENTRIES {
            return Err(SlotMapCapacityError::TooLarge {
                requested: max_entries,
                max: Self::MAX_ENTRIES,
            });
        }
        let table_capacity = (max_entries * 2).next_power_of_two();
        debug_assert!(table_capacity.is_power_of_two());
        debug_assert!(table_capacity >= max_entries * 2);

        let slots = vec![EMPTY_SLOT; table_capacity].into_boxed_slice();
        Ok(Self {
            slots,
            mask: table_capacity - 1,
            max_entries,
            len: 0,
        })
    }

    /// Returns the number of live entries currently stored in the map.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the map contains no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the configured maximum number of live entries this map accepts.
    #[inline]
    pub fn max_entries(&self) -> usize {
        self.max_entries
    }

    /// Returns the fixed power-of-two number of backing slots (`>= 2 * max_entries()`).
    #[inline]
    pub fn table_capacity(&self) -> usize {
        self.slots.len()
    }

    /// Returns the value associated with `key`, or `None` if `key` is absent.
    #[inline]
    pub fn get(&self, key: u32) -> Option<usize> {
        let mut idx = self.bucket_index(key);
        loop {
            let slot = self.slots[idx];
            if !slot.occupied {
                return None;
            }
            if slot.key == key {
                return Some(slot.value);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Returns `true` if `key` is present in the map.
    #[inline]
    pub fn contains_key(&self, key: u32) -> bool {
        self.get(key).is_some()
    }

    /// Inserts `(key, value)` into the map, or updates the value if `key` is already present.
    ///
    /// - If `key` is already present, replaces its value in place and returns `Ok(Some(old))`,
    ///   even when `self.len() == self.max_entries()`.
    /// - If `key` is absent and `self.len() < self.max_entries()`, stores `(key, value)` and
    ///   returns `Ok(None)`.
    /// - If `key` is absent and `self.len() == self.max_entries()`, refuses with
    ///   `Err(SlotMapFull)` without mutating the map.
    #[inline]
    pub fn insert(&mut self, key: u32, value: usize) -> Result<Option<usize>, SlotMapFull> {
        let mut idx = self.bucket_index(key);
        loop {
            let slot = &mut self.slots[idx];
            if !slot.occupied {
                if self.len == self.max_entries {
                    return Err(SlotMapFull);
                }
                *slot = Slot {
                    value,
                    key,
                    occupied: true,
                };
                self.len += 1;
                return Ok(None);
            }
            if slot.key == key {
                let previous = slot.value;
                slot.value = value;
                return Ok(Some(previous));
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Removes `key` from the map and returns its associated value, or `None` if `key` is absent.
    ///
    /// Restores linear-probe contiguity via tombstone-free backward-shift deletion.
    #[inline]
    pub fn remove(&mut self, key: u32) -> Option<usize> {
        let mut idx = self.bucket_index(key);
        loop {
            let slot = self.slots[idx];
            if !slot.occupied {
                return None;
            }
            if slot.key == key {
                let removed = slot.value;
                self.backward_shift(idx);
                self.len -= 1;
                return Some(removed);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Removes all entries without reallocating the backing table.
    pub fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        self.slots.fill(EMPTY_SLOT);
        self.len = 0;
    }

    /// Iterates over all `(key, value)` pairs currently stored in the map in slot order.
    pub fn iter(&self) -> U32SlotMapIter<'_> {
        U32SlotMapIter {
            inner: self.slots.iter(),
            remaining: self.len,
        }
    }

    #[inline]
    fn bucket_index(&self, key: u32) -> usize {
        (mix32(key) as usize) & self.mask
    }

    /// Closes the vacated slot at `hole` by shifting backward any subsequent entry in the same
    /// probe cluster whose cyclic probe path `[home, curr)` passes through `hole`.
    #[inline]
    fn backward_shift(&mut self, mut hole: usize) {
        let mask = self.mask;
        let mut curr = (hole + 1) & mask;
        loop {
            let slot = self.slots[curr];
            if !slot.occupied {
                self.slots[hole] = EMPTY_SLOT;
                return;
            }
            let home = self.bucket_index(slot.key);
            // `hole` lies on the cyclic path `[home, curr)` iff stepping backward from `curr`
            // reaches `hole` no later than `home`.
            let dist_from_home = curr.wrapping_sub(home) & mask;
            let dist_from_hole = curr.wrapping_sub(hole) & mask;
            if dist_from_home >= dist_from_hole {
                self.slots[hole] = slot;
                hole = curr;
            }
            curr = (curr + 1) & mask;
        }
    }
}

impl fmt::Debug for U32SlotMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct Entries<'a>(&'a U32SlotMap);

        impl fmt::Debug for Entries<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_map().entries(self.0.iter()).finish()
            }
        }

        f.debug_struct("U32SlotMap")
            .field("len", &self.len)
            .field("max_entries", &self.max_entries)
            .field("table_capacity", &self.slots.len())
            .field("entries", &Entries(self))
            .finish()
    }
}

impl<'a> IntoIterator for &'a U32SlotMap {
    type Item = (u32, usize);
    type IntoIter = U32SlotMapIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Iterator over `(u32, usize)` entries in a [`U32SlotMap`].
#[derive(Clone, Debug)]
pub struct U32SlotMapIter<'a> {
    inner: Iter<'a, Slot>,
    remaining: usize,
}

impl Iterator for U32SlotMapIter<'_> {
    type Item = (u32, usize);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        for slot in self.inner.by_ref() {
            if slot.occupied {
                self.remaining -= 1;
                return Some((slot.key, slot.value));
            }
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for U32SlotMapIter<'_> {}

impl FusedIterator for U32SlotMapIter<'_> {}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, HashSet};

    /// Verifies every structural invariant of `map` and exact equivalence with `expected`.
    fn assert_invariants(map: &U32SlotMap, expected: &HashMap<u32, usize>) {
        let cap = map.table_capacity();
        assert!(cap.is_power_of_two());
        assert_eq!(map.mask, cap - 1);
        assert!(map.len() <= map.max_entries());
        assert!(map.max_entries() * 2 <= cap);
        assert_eq!(map.len(), expected.len());
        assert_eq!(map.is_empty(), expected.is_empty());

        let mut seen_keys = HashSet::with_capacity(map.len());
        let mut occupied_count = 0usize;

        for (idx, slot) in map.slots.iter().enumerate() {
            if !slot.occupied {
                continue;
            }
            occupied_count += 1;
            assert!(
                seen_keys.insert(slot.key),
                "duplicate key {} found at slot {idx}",
                slot.key
            );
            assert_eq!(
                expected.get(&slot.key).copied(),
                Some(slot.value),
                "slot {idx} holds ({}, {}), expected {:?}",
                slot.key,
                slot.value,
                expected.get(&slot.key)
            );

            // Probe-chain contiguity invariant: no empty slot may lie between `home` and `idx`.
            let home = map.bucket_index(slot.key);
            let mut cursor = home;
            while cursor != idx {
                assert!(
                    map.slots[cursor].occupied,
                    "broken probe chain for key {} (home={home}, slot={idx}): gap at {cursor}",
                    slot.key
                );
                cursor = (cursor + 1) & map.mask;
            }
        }

        assert_eq!(occupied_count, map.len());
        assert!(
            occupied_count < cap,
            "at least one slot must remain unoccupied"
        );

        for (&key, &val) in expected {
            assert_eq!(map.get(key), Some(val), "missing key {key}");
            assert!(map.contains_key(key), "contains_key false for {key}");
        }

        let iter = map.iter();
        assert_eq!(iter.len(), expected.len());
        let collected: HashMap<u32, usize> = iter.collect();
        assert_eq!(collected, *expected);
    }

    /// Finds `count` distinct `u32` keys starting from `start` whose home bucket equals `target`.
    fn keys_for_bucket(map: &U32SlotMap, target: usize, count: usize, start: u32) -> Vec<u32> {
        let mut found = Vec::with_capacity(count);
        let mut candidate = start;
        while found.len() < count {
            if map.bucket_index(candidate) == target {
                found.push(candidate);
            }
            candidate = candidate.wrapping_add(1);
        }
        found
    }

    /// Generates all permutations of `items` deterministically (Heap's algorithm).
    fn permutations<T: Copy>(items: &[T]) -> Vec<Vec<T>> {
        let mut out = Vec::new();
        let mut arr = items.to_vec();
        let n = arr.len();
        let mut c = vec![0usize; n];
        out.push(arr.clone());
        let mut i = 0;
        while i < n {
            if c[i] < i {
                if i % 2 == 0 {
                    arr.swap(0, i);
                } else {
                    arr.swap(c[i], i);
                }
                out.push(arr.clone());
                c[i] += 1;
                i = 0;
            } else {
                c[i] = 0;
                i += 1;
            }
        }
        out
    }

    struct Xorshift64(u64);

    impl Xorshift64 {
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    #[test]
    fn slot_layout_is_compact() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<Slot>(), 16);
            assert_eq!(size_of::<Result<Option<usize>, SlotMapFull>>(), 16);
        }
        #[cfg(target_pointer_width = "32")]
        {
            assert_eq!(size_of::<Slot>(), 12);
        }
    }

    #[test]
    fn with_max_entries_validates_bounds_and_sizes_power_of_two() {
        let zero_err = U32SlotMap::with_max_entries(0).unwrap_err();
        assert_eq!(zero_err, SlotMapCapacityError::Zero);
        assert!(zero_err.to_string().contains('0'));

        for bad in [
            U32SlotMap::MAX_ENTRIES + 1,
            usize::MAX / 2,
            usize::MAX / 2 + 1,
            usize::MAX,
        ] {
            let err = U32SlotMap::with_max_entries(bad).unwrap_err();
            assert_eq!(
                err,
                SlotMapCapacityError::TooLarge {
                    requested: bad,
                    max: U32SlotMap::MAX_ENTRIES,
                }
            );
            assert!(err.to_string().contains(&bad.to_string()));
        }

        for (max_entries, expected_cap) in [
            (1, 2),
            (2, 4),
            (3, 8),
            (4, 8),
            (5, 16),
            (8, 16),
            (9, 32),
            (100, 256),
            (128, 256),
            (129, 512),
        ] {
            let map = U32SlotMap::with_max_entries(max_entries).unwrap();
            assert_eq!(map.max_entries(), max_entries);
            assert_eq!(map.table_capacity(), expected_cap);
            assert!(map.table_capacity().is_power_of_two());
            assert!(map.table_capacity() >= 2 * max_entries);
            assert_eq!(map.len(), 0);
            assert!(map.is_empty());
        }
    }

    #[test]
    fn crud_full_domain_updates_at_capacity_and_refuses_when_full() {
        let mut map = U32SlotMap::with_max_entries(4).unwrap();
        let mut expected = HashMap::new();

        // Empty lookups, removals, and idempotent clear.
        assert_eq!(map.get(0), None);
        assert_eq!(map.get(u32::MAX), None);
        assert!(!map.contains_key(0));
        assert_eq!(map.remove(0), None);
        map.clear();
        assert_invariants(&map, &expected);

        // Full u32 key domain (including 0 and u32::MAX) and full usize value domain (0 and usize::MAX).
        let pairs = [
            (0u32, 0usize),
            (1u32, usize::MAX),
            (u32::MAX - 1, 42usize),
            (u32::MAX, usize::MAX - 1),
        ];
        for (k, v) in pairs {
            assert_eq!(map.insert(k, v), Ok(None));
            expected.insert(k, v);
            assert_invariants(&map, &expected);
        }

        // Updating existing keys succeeds even when at max_entries.
        assert_eq!(map.insert(0, usize::MAX), Ok(Some(0)));
        expected.insert(0, usize::MAX);
        assert_eq!(map.insert(u32::MAX, 0), Ok(Some(usize::MAX - 1)));
        expected.insert(u32::MAX, 0);
        assert_invariants(&map, &expected);

        // Inserting a new key at max_entries refuses cleanly with zero mutation.
        let full_err = map.insert(7, 999).unwrap_err();
        assert_eq!(full_err, SlotMapFull);
        assert!(!full_err.to_string().is_empty());
        assert!(!map.contains_key(7));
        assert_eq!(map.get(7), None);
        assert_invariants(&map, &expected);

        // Removing an absent key is a no-op.
        assert_eq!(map.remove(7), None);
        assert_invariants(&map, &expected);

        // Remove one entry, then insert a new key into the freed capacity.
        assert_eq!(map.remove(1), Some(usize::MAX));
        expected.remove(&1);
        assert_eq!(map.remove(1), None);
        assert_invariants(&map, &expected);

        assert_eq!(map.insert(7, 999), Ok(None));
        expected.insert(7, 999);
        assert_invariants(&map, &expected);

        // Debug, Clone, and IntoIterator for &U32SlotMap.
        let cloned = map.clone();
        assert_invariants(&cloned, &expected);
        let debug_text = format!("{map:?}");
        assert!(debug_text.contains("U32SlotMap"));
        assert!(debug_text.contains("max_entries: 4"));
        let via_into_iter: HashMap<u32, usize> = (&map).into_iter().collect();
        assert_eq!(via_into_iter, expected);

        // ExactSizeIterator, mid-iteration Clone, and FusedIterator checks.
        let mut iter = map.iter();
        assert_eq!(iter.len(), 4);
        let first = iter.next().unwrap();
        assert_eq!(iter.len(), 3);
        let second = iter.next().unwrap();
        assert_eq!(iter.len(), 2);

        let mid_clone = iter.clone();
        assert_eq!(mid_clone.len(), 2);
        let remaining_from_clone: Vec<(u32, usize)> = mid_clone.collect();

        let mut remaining_from_orig = Vec::with_capacity(2);
        for expected_remaining in [1usize, 0] {
            remaining_from_orig.push(iter.next().unwrap());
            assert_eq!(iter.len(), expected_remaining);
        }
        assert_eq!(remaining_from_clone, remaining_from_orig);

        let mut combined = vec![first, second];
        combined.extend(remaining_from_orig);
        assert_eq!(
            combined.into_iter().collect::<HashMap<u32, usize>>(),
            expected
        );
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next(), None);

        // Clear resets and allows immediate reuse without losing capacity.
        map.clear();
        expected.clear();
        assert_invariants(&map, &expected);
        assert_eq!(map.insert(0, 123), Ok(None));
        expected.insert(0, 123);
        assert_invariants(&map, &expected);
    }

    #[test]
    fn single_entry_map_handles_collisions_and_wraparound() {
        let mut map = U32SlotMap::with_max_entries(1).unwrap();
        assert_eq!(map.table_capacity(), 2);

        let k0 = keys_for_bucket(&map, 0, 2, 0);
        let k1 = keys_for_bucket(&map, 1, 2, 0);

        for (first, second) in [(k0[0], k0[1]), (k1[0], k1[1]), (k1[0], k0[0])] {
            assert_eq!(map.insert(first, 10), Ok(None));
            assert_eq!(map.insert(first, 20), Ok(Some(10)));
            assert_eq!(map.insert(second, 30), Err(SlotMapFull));
            assert_eq!(map.get(first), Some(20));
            assert_eq!(map.get(second), None);
            assert_eq!(map.remove(second), None);
            assert_eq!(map.remove(first), Some(20));
            assert!(map.is_empty());
        }
    }

    #[test]
    fn backward_shift_wraparound_all_deletion_orders_preserve_invariants() {
        let base = U32SlotMap::with_max_entries(4).unwrap();
        assert_eq!(base.table_capacity(), 8);

        let b6 = keys_for_bucket(&base, 6, 4, 0);
        let b7 = keys_for_bucket(&base, 7, 4, 100);
        let b0 = keys_for_bucket(&base, 0, 4, 200);
        let b1 = keys_for_bucket(&base, 1, 4, 300);

        // Scenarios that force clusters to wrap across index 7 -> 0 -> 1 -> 2:
        // 1. All four keys hash to bucket 7 (occupying 7, 0, 1, 2).
        // 2. Keys with homes [6, 7, 7, 0] (occupying 6, 7, 0, 1).
        // 3. Keys with homes [7, 0, 7, 1] (unmoved home=0 sits between hole=7 and home=7 at slot 2).
        // 4. Keys with homes [7, 7, 0, 1] (displaced home=7 wraps to 0, pushing home=0 and home=1).
        // 5. Keys with homes [6, 6, 7, 1] (two clusters meet across wraparound).
        let scenarios: [[u32; 4]; 5] = [
            [b7[0], b7[1], b7[2], b7[3]],
            [b6[0], b7[0], b7[1], b0[0]],
            [b7[0], b0[0], b7[1], b1[0]],
            [b7[0], b7[1], b0[0], b1[0]],
            [b6[0], b6[1], b7[0], b1[0]],
        ];

        for scenario in scenarios {
            for order in permutations(&scenario) {
                let mut map = U32SlotMap::with_max_entries(4).unwrap();
                let mut expected = HashMap::new();
                for (val, &key) in scenario.iter().enumerate() {
                    assert_eq!(map.insert(key, val), Ok(None));
                    expected.insert(key, val);
                    assert_invariants(&map, &expected);
                }

                for key in order {
                    let removed = map.remove(key);
                    assert_eq!(removed, expected.remove(&key));
                    assert_invariants(&map, &expected);
                }
                assert!(map.is_empty());
            }
        }
    }

    #[test]
    fn backward_shift_wraparound_interleaved_insert_and_delete() {
        let mut map = U32SlotMap::with_max_entries(8).unwrap();
        assert_eq!(map.table_capacity(), 16);

        let b14 = keys_for_bucket(&map, 14, 3, 0);
        let b15 = keys_for_bucket(&map, 15, 4, 1_000);
        let b0 = keys_for_bucket(&map, 0, 3, 2_000);
        let b1 = keys_for_bucket(&map, 1, 3, 3_000);
        let b2 = keys_for_bucket(&map, 2, 2, 4_000);

        let mut expected = HashMap::new();
        // Build an 8-slot contiguous cluster spanning indices 14, 15, 0, 1, 2, 3, 4, 5.
        let initial = [
            (b14[0], 10),
            (b15[0], 20),
            (b0[0], 30),
            (b15[1], 40),
            (b1[0], 50),
            (b14[1], 60),
            (b2[0], 70),
            (b15[2], 80),
        ];
        for (k, v) in initial {
            assert_eq!(map.insert(k, v), Ok(None));
            expected.insert(k, v);
            assert_invariants(&map, &expected);
        }
        assert_eq!(map.insert(b0[1], 999), Err(SlotMapFull));
        assert_invariants(&map, &expected);

        // Delete head, middle, and tail entries while re-inserting colliding keys across wraparound.
        let ops: [(bool, u32, usize); 14] = [
            (false, b14[0], 0), // head before wrap
            (true, b15[3], 90),
            (false, b0[0], 0), // right after wrap
            (true, b0[1], 100),
            (false, b15[0], 0), // exactly at table_capacity - 1
            (true, b1[1], 110),
            (false, b15[2], 0), // tail of wrapped cluster
            (true, b14[2], 120),
            (false, b1[0], 0),
            (true, b2[1], 130),
            (false, b14[1], 0),
            (false, b2[0], 0),
            (true, b0[2], 140),
            (true, b1[2], 150),
        ];

        for (is_insert, key, val) in ops {
            if is_insert {
                let prev = expected.insert(key, val);
                assert_eq!(map.insert(key, val), Ok(prev));
            } else {
                let prev = expected.remove(&key);
                assert_eq!(map.remove(key), prev);
            }
            assert_invariants(&map, &expected);
        }
    }

    #[test]
    fn model_check_against_hashmap() {
        let mut rng = Xorshift64(0x9E37_79B9_7F4A_7C15);
        let steps = if cfg!(miri) { 250 } else { 8_000 };

        for max_entries in [1usize, 3, 7, 16, 64] {
            let mut map = U32SlotMap::with_max_entries(max_entries).unwrap();
            let mut model: HashMap<u32, usize> = HashMap::new();
            let key_span = (max_entries as u32) * 3;
            let check_every = if max_entries <= 16 { 1 } else { 64 };

            for step in 0..steps {
                let roll = rng.next_u64() % 100;
                // Mix dense keys, sequential odd/even stream IDs, and extreme u32 edge keys.
                let key = match rng.next_u64() % 16 {
                    0 => 0,
                    1 => u32::MAX,
                    2 => 1 + 2 * ((rng.next_u64() as u32) % key_span),
                    3 => 2 + 2 * ((rng.next_u64() as u32) % key_span),
                    _ => (rng.next_u64() as u32) % key_span,
                };

                if roll < 45 {
                    let value = match rng.next_u64() % 8 {
                        0 => 0,
                        1 => usize::MAX,
                        _ => rng.next_u64() as usize,
                    };
                    if model.contains_key(&key) || model.len() < max_entries {
                        let prev = model.insert(key, value);
                        assert_eq!(map.insert(key, value), Ok(prev));
                    } else {
                        assert_eq!(map.insert(key, value), Err(SlotMapFull));
                    }
                } else if roll < 80 {
                    let prev = model.remove(&key);
                    assert_eq!(map.remove(key), prev);
                } else if roll < 97 {
                    assert_eq!(map.get(key), model.get(&key).copied());
                    assert_eq!(map.contains_key(key), model.contains_key(&key));
                } else {
                    map.clear();
                    model.clear();
                }

                if step % check_every == 0 {
                    assert_invariants(&map, &model);
                }
            }
            assert_invariants(&map, &model);
        }
    }

    #[test]
    fn sequential_odd_and_even_keys_distribute_across_all_buckets() {
        let map = U32SlotMap::with_max_entries(32).unwrap();
        let cap = map.table_capacity();
        assert_eq!(cap, 64);

        for start in [1u32, 2u32] {
            let mut hits = vec![0usize; cap];
            for i in 0..2_048u32 {
                let key = start + i * 2;
                hits[map.bucket_index(key)] += 1;
            }
            for (bucket, &count) in hits.iter().enumerate() {
                assert!(
                    count > 0,
                    "sequential keys starting at {start} never hit bucket {bucket}"
                );
            }
        }
    }
}
