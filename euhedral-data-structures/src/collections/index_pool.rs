//! Preallocated fixed-capacity free-index stack with `O(1)` double-release protection.

/// A fixed-capacity pool of dense slot indices `0..capacity` with `O(1)` [`acquire`](Self::acquire)
/// and [`release`](Self::release), zero allocations after construction, and structural protection
/// against out-of-bounds or duplicate releases.
///
/// Indices are handed out in `0, 1, 2, ...` order initially and reused LIFO after release for
/// cache locality. A compact 1-bit-per-slot occupancy bitset refuses any duplicate or out-of-bounds
/// [`release`](Self::release) without corrupting the free stack.
///
/// Plain single-owner structure: all mutations require `&mut self`.
#[derive(Clone, Debug)]
pub struct IndexPool {
    free: Vec<usize>,
    in_use: Vec<u64>,
    available: usize,
}

impl IndexPool {
    /// Creates a pool holding indices `0..capacity`, all initially available.
    pub fn new(capacity: usize) -> Self {
        let mut free = Vec::with_capacity(capacity);
        free.extend((0..capacity).rev());
        let words = capacity.div_ceil(64);
        Self {
            free,
            in_use: vec![0; words],
            available: capacity,
        }
    }

    /// Acquires one free index in `O(1)` time, or returns `None` when all indices are in use.
    #[inline]
    pub fn acquire(&mut self) -> Option<usize> {
        if self.available == 0 {
            return None;
        }
        self.available -= 1;
        let index = self.free[self.available];
        self.in_use[index >> 6] |= 1u64 << (index & 63);
        Some(index)
    }

    /// Returns `index` to the pool in `O(1)` time.
    ///
    /// Returns `true` if `index` was in use and is now free, or `false` without mutating the pool
    /// if `index >= capacity` or `index` was already free.
    #[inline]
    pub fn release(&mut self, index: usize) -> bool {
        if index >= self.free.len() {
            return false;
        }
        let word = &mut self.in_use[index >> 6];
        let bit = 1u64 << (index & 63);
        if (*word & bit) == 0 {
            return false;
        }
        *word &= !bit;
        self.free[self.available] = index;
        self.available += 1;
        true
    }

    /// Returns `true` if `index` is within `0..capacity` and currently acquired.
    #[inline]
    pub fn is_in_use(&self, index: usize) -> bool {
        if index >= self.free.len() {
            return false;
        }
        (self.in_use[index >> 6] & (1u64 << (index & 63))) != 0
    }

    /// Returns the number of indices currently available to [`acquire`](Self::acquire).
    #[inline]
    pub fn available(&self) -> usize {
        self.available
    }

    /// Returns the number of indices currently acquired.
    #[inline]
    pub fn in_use(&self) -> usize {
        self.free.len() - self.available
    }

    /// Returns the fixed total capacity of the pool.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.free.len()
    }

    /// Marks every index `0..capacity` available again (in `0, 1, 2, ...` acquisition order)
    /// without reallocating.
    pub fn reset(&mut self) {
        for (index, slot) in self.free.iter_mut().rev().enumerate() {
            *slot = index;
        }
        self.available = self.free.len();
        self.in_use.fill(0);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/collections/index_pool.rs"]
mod tests;
