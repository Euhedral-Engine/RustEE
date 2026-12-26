// verus: proven
//! Fixed power-of-two capacity open-addressing `u32 -> usize` hash map with tombstone-free
//! backward-shift deletion.

use std::iter::FusedIterator;

use euhedral_hashing::hasher_api::mix32;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use super::u32_slot_map_support::boxed_slots;
#[cfg(verus_keep_ghost)]
use super::verus::u32_slot_map::*;

verus! {

/// One table entry storing a `(u32, usize)` pair with an explicit occupancy flag so the full
/// `u32` key domain and full `usize` value domain are valid without reserved sentinels.
#[derive(Clone, Copy, Debug)]
pub(super) struct Slot {
    pub(super) value: usize,
    pub(super) key: u32,
    pub(super) occupied: bool,
}

const EMPTY_SLOT: Slot = Slot {
    value: 0,
    key: 0,
    occupied: false,
};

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

/// Refusal returned by [`U32SlotMap::insert`] when inserting a new key would exceed
/// [`U32SlotMap::max_entries`].
///
/// The map is left unchanged when this error is returned. Updating an already-present key
/// succeeds even when `len() == max_entries()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotMapFull;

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
pub struct U32SlotMap {
    slots: Box<[Slot]>,
    mask: usize,
    max_entries: usize,
    len: usize,
}

impl U32SlotMap {
    /// Maximum `max_entries` supported by [`with_max_entries`](Self::with_max_entries) on this
    /// target.
    pub const MAX_ENTRIES: usize = if usize::MAX > u32::MAX as usize {
        0x8000_0000usize
    } else {
        0x0400_0000usize
    };

    pub open spec fn maximum_entry_limit() -> usize {
        Self::MAX_ENTRIES
    }

    pub closed spec fn entries(&self) -> ISet<(u32, usize)> {
        pairs(self.slots@, -1)
    }

    pub closed spec fn entries_in_slot_order(&self) -> Seq<(u32, usize)> {
        entries_after(self.slots@, 0)
    }

    pub closed spec fn entry_limit(&self) -> usize {
        self.max_entries
    }

    pub closed spec fn capacity(&self) -> nat {
        self.slots@.len()
    }

    pub closed spec fn entry_count(&self) -> usize {
        self.len
    }

    pub closed spec fn well_formed(&self) -> bool {
        &&& self.max_entries > 0
        &&& self.len <= self.max_entries
        &&& 2 * self.max_entries <= self.capacity()
        &&& self.capacity() == self.mask + 1
        &&& self.capacity() <= usize::MAX
        &&& power_of_two(self.capacity() as usize)
        &&& valid(self.slots@, self.len)
    }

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
    pub fn with_max_entries(max_entries: usize) -> (result: Result<Self, SlotMapCapacityError>)
        ensures
            match result {
                Ok(map) => 0 < max_entries <= Self::maximum_entry_limit()
                    && map.well_formed()
                    && map.entry_limit() == max_entries
                    && map.entry_count() == 0
                    && map.entries() =~= ISet::empty()
                    && map.capacity() / 2 < 2 * max_entries,
                Err(SlotMapCapacityError::Zero) => max_entries == 0,
                Err(SlotMapCapacityError::TooLarge { requested, max }) =>
                    requested == max_entries && max == Self::maximum_entry_limit() && max_entries > max,
            },
    {
        if max_entries == 0 {
            return Err(SlotMapCapacityError::Zero);
        }
        if max_entries > Self::MAX_ENTRIES {
            return Err(SlotMapCapacityError::TooLarge {
                requested: max_entries,
                max: Self::MAX_ENTRIES,
            });
        }
        let minimum = max_entries * 2;
        let mut table_capacity = 2usize;
        proof {
            assert(2usize & 1usize == 0) by (bit_vector);
            assert(power_of_two(table_capacity));
        }
        while table_capacity < minimum
            invariant
                2 <= minimum <= isize::MAX as usize,
                2 <= table_capacity,
                table_capacity / 2 < minimum,
                power_of_two(table_capacity),
            decreases usize::MAX - table_capacity,
        {
            proof { doubled_capacity(table_capacity); }
            table_capacity *= 2;
        }
        let slots = boxed_slots(vec![EMPTY_SLOT; table_capacity]);
        proof { empty_table(slots@); }
        Ok(Self {
            slots,
            mask: table_capacity - 1,
            max_entries,
            len: 0,
        })
    }

    /// Returns the number of live entries currently stored in the map.
    #[inline]
    pub fn len(&self) -> (len: usize)
        ensures len == self.entry_count(),
        no_unwind
    {
        self.len
    }

    /// Returns `true` if the map contains no entries.
    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.entry_count() == 0),
        no_unwind
    {
        self.len == 0
    }

    /// Returns the configured maximum number of live entries this map accepts.
    #[inline]
    pub fn max_entries(&self) -> (limit: usize)
        ensures limit == self.entry_limit(),
        no_unwind
    {
        self.max_entries
    }

    /// Returns the fixed power-of-two number of backing slots (`>= 2 * max_entries()`).
    #[inline]
    pub fn table_capacity(&self) -> (capacity: usize)
        ensures capacity == self.capacity(),
        no_unwind
    {
        self.slots.len()
    }

    /// Returns the value associated with `key`, or `None` if `key` is absent.
    #[inline]
    pub fn get(&self, key: u32) -> (value: Option<usize>)
        requires self.well_formed(),
        ensures
            forall|candidate: usize| #[trigger] self.entries().contains((key, candidate))
                == (value == Some(candidate)),
        no_unwind
    {
        let idx = self.probe(key);
        let slot = self.slots[idx];
        proof { exact_lookup(self.slots@, key, idx as int); }
        if slot.occupied {
            Some(slot.value)
        } else {
            None
        }
    }

    /// Returns `true` if `key` is present in the map.
    #[inline]
    pub fn contains_key(&self, key: u32) -> (present: bool)
        requires self.well_formed(),
        ensures present == (exists|value: usize| #[trigger] self.entries().contains((key, value))),
        no_unwind
    {
        let result = self.get(key);
        proof {
            if let Some(value) = result {
                assert(self.entries().contains((key, value)));
            } else if exists|value: usize| #[trigger] self.entries().contains((key, value)) {
                let value = choose|value: usize| #[trigger] self.entries().contains((key, value));
                assert(result == Some(value));
            }
        }
        result.is_some()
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
    pub fn insert(&mut self, key: u32, value: usize) -> (result: Result<Option<usize>, SlotMapFull>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).entry_limit() == old(self).entry_limit(),
            final(self).capacity() == old(self).capacity(),
            match result {
                Ok(None) => old(self).entry_count() < old(self).entry_limit()
                    && final(self).entry_count() == old(self).entry_count() + 1
                    && (forall|prior: usize| !#[trigger] old(self).entries().contains((key, prior)))
                    && final(self).entries() =~= old(self).entries().insert((key, value)),
                Ok(Some(prior)) => old(self).entries().contains((key, prior))
                    && final(self).entry_count() == old(self).entry_count()
                    && final(self).entries() =~= old(self).entries().remove((key, prior)).insert((key, value)),
                Err(_) => old(self).entry_count() == old(self).entry_limit()
                    && (forall|prior: usize| !#[trigger] old(self).entries().contains((key, prior)))
                    && *final(self) == *old(self),
            },
        no_unwind
    {
        let idx = self.probe(key);
        let previous = self.slots[idx];
        let ghost prior = self.slots@;
        proof { probe_result(prior, key, idx as int); }
        if !previous.occupied && self.len == self.max_entries {
            return Err(SlotMapFull);
        }
        let slot = Slot { value, key, occupied: true };
        self.slots[idx] = slot;
        proof { inserted(prior, self.slots@, idx as int, slot); }
        if previous.occupied {
            Ok(Some(previous.value))
        } else {
            self.len += 1;
            Ok(None)
        }
    }

    /// Removes `key` from the map and returns its associated value, or `None` if `key` is absent.
    ///
    /// Restores linear-probe contiguity via tombstone-free backward-shift deletion.
    #[inline]
    pub fn remove(&mut self, key: u32) -> (removed: Option<usize>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).entry_limit() == old(self).entry_limit(),
            final(self).capacity() == old(self).capacity(),
            match removed {
                Some(value) => old(self).entries().contains((key, value))
                    && final(self).entry_count() + 1 == old(self).entry_count()
                    && final(self).entries() =~= old(self).entries().remove((key, value)),
                None => (forall|prior: usize| !#[trigger] old(self).entries().contains((key, prior)))
                    && *final(self) == *old(self),
            },
        no_unwind
    {
        let idx = self.probe(key);
        let slot = self.slots[idx];
        proof { probe_result(self.slots@, key, idx as int); }
        if !slot.occupied {
            return None;
        }
        self.backward_shift(idx);
        Some(slot.value)
    }

    /// Removes all entries without reallocating the backing table.
    pub fn clear(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).entry_limit() == old(self).entry_limit(),
            final(self).capacity() == old(self).capacity(),
            final(self).entry_count() == 0,
            final(self).entries() =~= ISet::empty(),
        no_unwind
    {
        if self.len == 0 {
            proof { no_live_entries(self.slots@); }
            return;
        }
        let capacity = self.slots.len();
        let mut idx = 0usize;
        while idx < capacity
            invariant
                idx <= capacity,
                self.slots@.len() == capacity,
                forall|i: int| 0 <= i < idx ==> #[trigger] self.slots@[i] == EMPTY_SLOT,
            decreases capacity - idx,
        {
            self.slots[idx] = EMPTY_SLOT;
            idx += 1;
        }
        proof { empty_table(self.slots@); }
        self.len = 0;
    }

    /// Iterates over all `(key, value)` pairs currently stored in the map in slot order.
    pub fn iter(&self) -> (iter: U32SlotMapIter<'_>)
        ensures
            iter.slot_entries() == self.entries_in_slot_order(),
            iter.reported_len() == self.entry_count(),
            iter.verified_source() == self.well_formed(),
            self.well_formed() ==> iter.slot_entries().len() == self.entry_count(),
            self.well_formed() ==> iter.slot_entries().no_duplicates(),
            forall|pair: (u32, usize)| #[trigger] iter.slot_entries().contains(pair)
                == self.entries().contains(pair),
        no_unwind
    {
        proof {
            iterator_count(self.slots@, 0);
            iterator_membership(self.slots@, 0);
        }
        U32SlotMapIter {
            slots: &self.slots,
            cursor: 0,
            remaining: self.len,
            verified: Ghost(self.well_formed()),
        }
    }

    #[inline]
    fn probe(&self, key: u32) -> (idx: usize)
        requires self.well_formed(),
        ensures
            idx < self.capacity(),
            if self.slots@[idx as int].occupied {
                self.slots@[idx as int].key == key
            } else {
                absent(self.slots@, key)
                    && forall|at: int|
                        0 <= at < self.capacity()
                        && #[trigger] path_contains(self.capacity() as int, bucket(key, self.capacity()), idx as int, at)
                        ==> self.slots@[at].occupied
            },
        no_unwind
    {
        let mut idx = self.bucket_index(key);
        let ghost home = idx as int;
        let ghost capacity = self.capacity() as int;
        let ghost vacant = vacancy(self.slots@, self.len);
        let ghost limit = distance(capacity, home, vacant);
        let ghost mut offset = 0int;
        loop
            invariant
                self.well_formed(),
                home == bucket(key, self.capacity()),
                capacity == self.capacity(),
                0 <= home < capacity,
                0 <= vacant < capacity,
                !self.slots@[vacant].occupied,
                limit == distance(capacity, home, vacant),
                0 <= offset <= limit < capacity,
                idx < capacity,
                offset == distance(capacity, home, idx as int),
                forall|at: int| 0 <= at < capacity
                    && #[trigger] distance(capacity, home, at) < offset
                    ==> self.slots@[at].occupied && self.slots@[at].key != key,
            decreases limit - offset,
        {
            let slot = self.slots[idx];
            if !slot.occupied {
                proof { absent_after_probe(self.slots@, key, idx as int); }
                return idx;
            }
            if slot.key == key {
                return idx;
            }
            let ghost prior = idx as int;
            proof {
                assert(offset < limit);
                step(self.capacity() as usize, idx);
            }
            idx = (idx + 1) & self.mask;
            proof {
                offset = offset + 1;
                assert(distance(capacity, home, idx as int) == offset);
                assert forall|at: int| 0 <= at < capacity && #[trigger] distance(capacity, home, at) < offset
                    implies self.slots@[at].occupied && self.slots@[at].key != key by {
                    if distance(capacity, home, at) == offset - 1 {
                        assert(at == prior);
                    }
                }
            }
        }
    }

    #[inline]
    fn bucket_index(&self, key: u32) -> (idx: usize)
        requires 0 < self.capacity() <= usize::MAX, self.capacity() == self.mask + 1,
        ensures idx == bucket(key, self.capacity()), idx < self.capacity(),
        no_unwind
    {
        let idx = (mix32(key) as usize) & self.mask;
        proof { bucket_in_range(key, self.capacity() as usize); }
        idx
    }

    /// Closes the vacated slot at `hole` by shifting entries whose probe paths pass through it.
    #[inline]
    fn backward_shift(&mut self, removed_index: usize)
        requires
            old(self).well_formed(),
            live(old(self).slots@, removed_index as int, -1),
        ensures
            final(self).well_formed(),
            final(self).entry_limit() == old(self).entry_limit(),
            final(self).capacity() == old(self).capacity(),
            final(self).entry_count() + 1 == old(self).entry_count(),
            final(self).entries() =~= old(self).entries().remove(
                (old(self).slots@[removed_index as int].key, old(self).slots@[removed_index as int].value)),
        no_unwind
    {
        let mut hole = removed_index;
        let mask = self.mask;
        let ghost original = self.slots@;
        let ghost capacity = self.capacity() as int;
        // An unchanged vacant slot gives the cyclic scan a fixed linear order.
        let ghost anchor = vacancy(original, self.len);
        let ghost removed = (original[hole as int].key, original[hole as int].value);
        proof {
            omit(original, hole as int);
            step(capacity as usize, hole);
            probe_count_positive(original, hole as int);
        }
        let mut curr = (hole + 1) & mask;
        proof { processed_through_hole(original, hole as int, curr as int, anchor); }
        // The old contents of the hole are excluded from the logical map until it is cleared.
        loop
            invariant
                self.mask == mask,
                capacity == mask + 1 == self.capacity(),
                original == old(self).slots@,
                capacity == original.len(),
                removed == (original[removed_index as int].key, original[removed_index as int].value),
                removed_index < capacity,
                capacity <= usize::MAX,
                power_of_two(capacity as usize),
                self.len == old(self).len,
                self.max_entries == old(self).max_entries,
                0 < self.len <= self.max_entries,
                2 * self.max_entries <= capacity,
                0 <= anchor < capacity,
                0 <= curr < capacity,
                live(self.slots@, hole as int, -1),
                !self.slots@[anchor].occupied,
                scan_order(capacity, anchor, hole as int) < scan_order(capacity, anchor, curr as int),
                occupied_indices(self.slots@, 0) == occupied_indices(original, 0),
                occupied_indices(original, 0).len() == self.len,
                unique(self.slots@, hole as int),
                reaches(self.slots@, hole as int),
                pairs(self.slots@, hole as int) == pairs(original, -1).remove(removed),
                processed(self.slots@, hole as int, curr as int, anchor),
            decreases capacity - scan_order(capacity, anchor, curr as int),
        {
            let slot = self.slots[curr];
            if !slot.occupied {
                let ghost before = self.slots@;
                proof { safe_to_close(before, hole as int, curr as int, anchor); }
                self.slots[hole] = EMPTY_SLOT;
                self.len -= 1;
                proof { close_hole(before, self.slots@, hole as int, self.len); }
                return;
            }
            let home = self.bucket_index(slot.key);
            let home_offset = curr.wrapping_sub(home);
            let hole_offset = curr.wrapping_sub(hole);
            let dist_from_home = home_offset & mask;
            let dist_from_hole = hole_offset & mask;
            let ghost before = self.slots@;
            let ghost old_hole = hole;
            proof {
                masked_distance(capacity as usize, home, curr, home_offset);
                masked_distance(capacity as usize, hole, curr, hole_offset);
                step(capacity as usize, curr);
                assert((dist_from_home >= dist_from_hole)
                    == path_contains(capacity, home as int, curr as int, hole as int));
            }
            if dist_from_home >= dist_from_hole {
                self.slots[hole] = slot;
                proof { shifted(before, self.slots@, anchor, hole as int, curr as int); }
                hole = curr;
            }
            let ghost previous = curr;
            curr = (curr + 1) & mask;
            proof {
                scanned_one(before, self.slots@, old_hole as int, hole as int, previous as int, curr as int, anchor);
            }
        }
    }
}

impl Clone for U32SlotMap {
    fn clone(&self) -> (cloned: Self)
        ensures
            cloned.well_formed() == self.well_formed(),
            cloned.entries() == self.entries(),
            cloned.entries_in_slot_order() == self.entries_in_slot_order(),
            cloned.entry_count() == self.entry_count(),
            cloned.entry_limit() == self.entry_limit(),
            cloned.capacity() == self.capacity(),
    {
        let capacity = self.slots.len();
        let mut slots = Vec::with_capacity(capacity);
        let mut index = 0usize;
        while index < capacity
            invariant
                index <= capacity == self.capacity(),
                slots@ == self.slots@.take(index as int),
            decreases capacity - index,
        {
            slots.push(self.slots[index]);
            index += 1;
        }
        let slots = boxed_slots(slots);
        proof { assert(self.slots@.take(capacity as int) =~= self.slots@); }
        Self {
            slots,
            mask: self.mask,
            max_entries: self.max_entries,
            len: self.len,
        }
    }
}

impl<'a> IntoIterator for &'a U32SlotMap {
    type Item = (u32, usize);
    type IntoIter = U32SlotMapIter<'a>;

    fn into_iter(self) -> (iter: Self::IntoIter)
        ensures
            iter.slot_entries() == self.entries_in_slot_order(),
            iter.reported_len() == self.entry_count(),
            iter.verified_source() == self.well_formed(),
            self.well_formed() ==> iter.slot_entries().len() == self.entry_count(),
            self.well_formed() ==> iter.slot_entries().no_duplicates(),
            forall|pair: (u32, usize)| #[trigger] iter.slot_entries().contains(pair)
                == self.entries().contains(pair),
    {
        self.iter()
    }
}

/// Iterator over `(u32, usize)` entries in a [`U32SlotMap`].
pub struct U32SlotMapIter<'a> {
    pub(super) slots: &'a [Slot],
    pub(super) cursor: usize,
    pub(super) remaining: usize,
    verified: Ghost<bool>,
}

impl<'a> U32SlotMapIter<'a> {
    pub closed spec fn slot_entries(&self) -> Seq<(u32, usize)> {
        entries_after(self.slots@, self.cursor as int)
    }

    pub closed spec fn reported_len(&self) -> usize {
        self.remaining
    }

    pub closed spec fn verified_source(&self) -> bool {
        self.verified@
    }

    #[verifier::type_invariant]
    spec fn valid(&self) -> bool {
        &&& self.cursor <= self.slots@.len()
        &&& (self.verified@ ==> self.remaining == self.slot_entries().len())
    }
}

impl Clone for U32SlotMapIter<'_> {
    fn clone(&self) -> (cloned: Self)
        ensures
            cloned.slot_entries() == self.slot_entries(),
            cloned.reported_len() == self.reported_len(),
            cloned.verified_source() == self.verified_source(),
    {
        proof { use_type_invariant(self); }
        Self {
            slots: self.slots,
            cursor: self.cursor,
            remaining: self.remaining,
            verified: self.verified,
        }
    }
}

impl Iterator for U32SlotMapIter<'_> {
    type Item = (u32, usize);

    #[inline]
    fn next(&mut self) -> (pair: Option<Self::Item>)
    {
        proof { use_type_invariant(&*self); }
        if self.remaining == 0 {
            return None;
        }
        let ghost prior = self.slot_entries();
        let mut cursor = self.cursor;
        let end = self.slots.len();
        while cursor < end
            invariant
                cursor <= end == self.slots@.len(),
                prior == entries_after(self.slots@, cursor as int),
                prior == old(self).slot_entries(),
                self.verified@ == old(self).verified@,
                self.remaining > 0,
                self.verified@ ==> prior.len() == self.remaining,
            decreases end - cursor,
        {
            let slot = self.slots[cursor];
            proof { advance_iterator(self.slots@, cursor as int); }
            cursor += 1;
            if slot.occupied {
                *self = Self {
                    slots: self.slots,
                    cursor,
                    remaining: self.remaining - 1,
                    verified: self.verified,
                };
                proof {
                    assert(self.slot_entries() == prior.drop_first());
                    assert(prior.len() > 0 && prior[0] == (slot.key, slot.value));
                    assert(IteratorSpec::produces(&*self) =~= IteratorSpec::produces(&*old(self)).drop_first());
                }
                return Some((slot.key, slot.value));
            }
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (hint: (usize, Option<usize>))
        ensures
            hint == (self.reported_len(), Some(self.reported_len())),
            self.verified_source() ==> hint.0 == self.slot_entries().len(),
    {
        proof { use_type_invariant(self); }
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for U32SlotMapIter<'_> {
    #[inline]
    fn len(&self) -> usize {
        proof { use_type_invariant(self); }
        self.remaining
    }
}

impl FusedIterator for U32SlotMapIter<'_> {}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/u32_slot_map.rs"]
mod tests;
