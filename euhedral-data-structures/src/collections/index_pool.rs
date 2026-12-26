// verus: proven
//! Preallocated fixed-capacity free-index stack with `O(1)` double-release protection.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::index_pool::{
    descending, initialized, locate, occupied, room_to_release, update_bit, valid,
};

verus! {

/// A fixed-capacity pool of dense slot indices `0..capacity` with `O(1)` [`acquire`](Self::acquire)
/// and [`release`](Self::release), zero allocations after construction, and structural protection
/// against out-of-bounds or duplicate releases.
///
/// Indices are handed out in `0, 1, 2, ...` order initially and reused LIFO after release for
/// cache locality. A compact 1-bit-per-slot occupancy bitset refuses any duplicate or out-of-bounds
/// [`release`](Self::release) without corrupting the free stack.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Debug)]
pub struct IndexPool {
    free: Vec<usize>,
    in_use: Vec<u64>,
    available: usize,
}

impl Clone for IndexPool {
    fn clone(&self) -> (copy: Self)
        ensures
            copy.well_formed() == self.well_formed(),
            copy.slots() == self.slots(),
            copy.free_indices() == self.free_indices(),
    {
        let copy = Self {
            free: self.free.clone(),
            in_use: self.in_use.clone(),
            available: self.available,
        };
        proof {
            assert(copy.free@ =~= self.free@);
            assert(copy.in_use@ =~= self.in_use@);
            assert(copy.free_indices() =~= self.free_indices());
        }
        copy
    }
}

impl IndexPool {
    pub closed spec fn free_indices(&self) -> Seq<usize> {
        self.free@.take(self.available as int)
    }

    pub closed spec fn slots(&self) -> usize {
        self.free@.len() as usize
    }

    pub closed spec fn well_formed(&self) -> bool {
        self.available <= self.free@.len()
            && valid(self.free_indices(), self.in_use@, self.slots())
    }

    /// Creates a pool holding indices `0..capacity`, all initially available.
    pub fn new(capacity: usize) -> (pool: Self)
        ensures
            pool.well_formed(),
            pool.slots() == capacity,
            pool.free_indices().len() == capacity,
            forall|i: int| 0 <= i < capacity ==> #[trigger] pool.free_indices()[i] == capacity - 1 - i,
    {
        let mut free = Vec::with_capacity(capacity);
        let mut remaining = capacity;
        while remaining > 0
            invariant
                remaining <= capacity,
                free@.len() == capacity - remaining,
                descending(free@, capacity as nat),
            decreases remaining,
        {
            remaining -= 1;
            free.push(remaining);
        }
        let words = capacity / 64 + if capacity & 63 == 0 { 0 } else { 1 };
        let in_use = vec![0u64; words];
        proof {
            assert((capacity & 63) == capacity % 64) by (bit_vector);
            assert(words == (capacity as nat + 63) / 64);
            initialized(free@, in_use@, capacity);
            assert(free@.take(capacity as int) =~= free@);
        }
        Self {
            free,
            in_use,
            available: capacity,
        }
    }

    /// Acquires one free index in `O(1)` time, or returns `None` when all indices are in use.
    #[inline]
    pub fn acquire(&mut self) -> (index: Option<usize>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots() == old(self).slots(),
            match index {
                Some(slot) => old(self).free_indices().len() > 0
                    && slot == old(self).free_indices().last()
                    && final(self).free_indices() == old(self).free_indices().drop_last(),
                None => old(self).free_indices().len() == 0 && *final(self) == *old(self),
            },
    {
        let ghost prior = self.free_indices();
        let ghost words = self.in_use@;
        let ghost capacity = self.slots();
        if self.available == 0 {
            return None;
        }
        self.available -= 1;
        let index = self.free[self.available];
        proof {
            assert(index == prior.last());
            locate(index, capacity);
        }
        let word = index >> 6;
        self.in_use[word] |= 1u64 << ((index & 63) as u64);
        proof {
            let free = self.free_indices();
            assert(free =~= prior.drop_last());
            assert forall|slot: usize| slot < capacity implies #[trigger] occupied(self.in_use@, slot)
                == !free.contains(slot) by {
                locate(slot, capacity);
                update_bit(words, self.in_use@, index, slot, true);
                if slot == index {
                    assert(!free.contains(slot));
                } else {
                    assert(free.contains(slot) == prior.contains(slot));
                }
            }
        }
        Some(index)
    }

    /// Returns `index` to the pool in `O(1)` time.
    ///
    /// Returns `true` if `index` was in use and is now free, or `false` without mutating the pool
    /// if `index >= capacity` or `index` was already free.
    #[inline]
    pub fn release(&mut self, index: usize) -> (released: bool)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots() == old(self).slots(),
            released == (index < old(self).slots() && !old(self).free_indices().contains(index)),
            released ==> final(self).free_indices() == old(self).free_indices().push(index),
            !released ==> *final(self) == *old(self),
    {
        let ghost prior = self.free_indices();
        let ghost words = self.in_use@;
        let ghost capacity = self.slots();
        if index >= self.free.len() {
            return false;
        }
        proof {
            locate(index, capacity);
        }
        let word = index >> 6;
        let value = self.in_use[word];
        let bit = 1u64 << ((index & 63) as u64);
        if (value & bit) == 0 {
            proof {
                assert(!occupied(words, index));
            }
            return false;
        }
        proof {
            assert(occupied(words, index));
            room_to_release(prior, capacity, index);
        }
        self.in_use[word] = value & !bit;
        self.free[self.available] = index;
        self.available += 1;
        proof {
            let free = self.free_indices();
            assert(free =~= prior.push(index));
            assert forall|slot: usize| slot < capacity implies #[trigger] occupied(self.in_use@, slot)
                == !free.contains(slot) by {
                locate(slot, capacity);
                update_bit(words, self.in_use@, index, slot, false);
                if slot == index {
                    assert(free[prior.len() as int] == index);
                    assert(free.contains(slot));
                } else if free.contains(slot) {
                    let i = choose|i: int| 0 <= i < free.len() && free[i] == slot;
                    assert(prior[i] == slot);
                    assert(prior.contains(slot));
                } else if prior.contains(slot) {
                    let i = choose|i: int| 0 <= i < prior.len() && prior[i] == slot;
                    assert(free[i] == slot);
                    assert(free.contains(slot));
                }
            }
        }
        true
    }

    /// Returns `true` if `index` is within `0..capacity` and currently acquired.
    #[inline]
    pub fn is_in_use(&self, index: usize) -> (in_use: bool)
        requires self.well_formed(),
        ensures in_use == (index < self.slots() && !self.free_indices().contains(index)),
    {
        if index >= self.free.len() {
            return false;
        }
        proof {
            locate(index, self.slots());
        }
        let in_use = (self.in_use[index >> 6] & (1u64 << ((index & 63) as u64))) != 0;
        proof {
            assert(in_use == occupied(self.in_use@, index));
        }
        in_use
    }

    /// Returns the number of indices currently available to [`acquire`](Self::acquire).
    #[inline]
    pub fn available(&self) -> (available: usize)
        requires self.well_formed(),
        ensures available == self.free_indices().len(),
    {
        self.available
    }

    /// Returns the number of indices currently acquired.
    #[inline]
    pub fn in_use(&self) -> (in_use: usize)
        requires self.well_formed(),
        ensures in_use as int == self.slots() as int - self.free_indices().len(),
    {
        self.free.len() - self.available
    }

    /// Returns the fixed total capacity of the pool.
    #[inline]
    pub fn capacity(&self) -> (capacity: usize)
        ensures capacity == self.slots(),
    {
        self.free.len()
    }

    /// Marks every index `0..capacity` available again (in `0, 1, 2, ...` acquisition order)
    /// without reallocating.
    pub fn reset(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).slots() == old(self).slots(),
            final(self).free_indices().len() == final(self).slots(),
            forall|i: int| 0 <= i < final(self).slots() ==>
                #[trigger] final(self).free_indices()[i] == final(self).slots() - 1 - i,
    {
        let capacity = self.free.len();
        let mut i = 0;
        while i < capacity
            invariant
                i <= capacity,
                self.free@.len() == capacity,
                descending(self.free@.take(i as int), capacity as nat),
            decreases capacity - i,
        {
            let ghost completed = self.free@.take(i as int);
            self.free[i] = capacity - 1 - i;
            i += 1;
            proof {
                assert(self.free@.take(i as int) =~= completed.push((capacity - i) as usize));
            }
        }
        self.available = capacity;
        let words = self.in_use.len();
        let mut i = 0;
        while i < words
            invariant
                i <= words,
                self.in_use@.len() == words,
                forall|j: int| 0 <= j < i ==> #[trigger] self.in_use@[j] == 0,
            decreases words - i,
        {
            self.in_use[i] = 0;
            i += 1;
        }
        proof {
            assert(self.free_indices() =~= self.free@);
            initialized(self.free@, self.in_use@, capacity);
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/index_pool.rs"]
mod tests;
