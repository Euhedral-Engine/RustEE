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
#[path = "../../tests/unit/collections/u32_slot_map.rs"]
mod tests;
