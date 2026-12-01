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
    capacity: usize,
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
            capacity,
        }
    }

    /// Acquires one free index in `O(1)` time, or returns `None` when all indices are in use.
    #[inline]
    pub fn acquire(&mut self) -> Option<usize> {
        let index = self.free.pop()?;
        self.in_use[index >> 6] |= 1u64 << (index & 63);
        Some(index)
    }

    /// Returns `index` to the pool in `O(1)` time.
    ///
    /// Returns `true` if `index` was in use and is now free, or `false` without mutating the pool
    /// if `index >= capacity` or `index` was already free.
    #[inline]
    pub fn release(&mut self, index: usize) -> bool {
        if index >= self.capacity {
            return false;
        }
        let word = &mut self.in_use[index >> 6];
        let bit = 1u64 << (index & 63);
        if (*word & bit) == 0 {
            return false;
        }
        *word &= !bit;
        self.free.push(index);
        true
    }

    /// Returns `true` if `index` is within `0..capacity` and currently acquired.
    #[inline]
    pub fn is_in_use(&self, index: usize) -> bool {
        if index >= self.capacity {
            return false;
        }
        (self.in_use[index >> 6] & (1u64 << (index & 63))) != 0
    }

    /// Returns the number of indices currently available to [`acquire`](Self::acquire).
    #[inline]
    pub fn available(&self) -> usize {
        self.free.len()
    }

    /// Returns the number of indices currently acquired.
    #[inline]
    pub fn in_use(&self) -> usize {
        self.capacity - self.free.len()
    }

    /// Returns the fixed total capacity of the pool.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Marks every index `0..capacity` available again (in `0, 1, 2, ...` acquisition order)
    /// without reallocating.
    pub fn reset(&mut self) {
        self.free.clear();
        self.free.extend((0..self.capacity).rev());
        self.in_use.fill(0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_capacity_pool_behaves_cleanly() {
        let mut pool = IndexPool::new(0);
        assert_eq!(pool.capacity(), 0);
        assert_eq!(pool.available(), 0);
        assert_eq!(pool.in_use(), 0);
        assert_eq!(pool.acquire(), None);
        assert!(!pool.release(0));
        assert!(!pool.is_in_use(0));
        pool.reset();
        assert_eq!(pool.available(), 0);
    }

    #[test]
    fn acquire_yields_ascending_order_then_reuses_lifo_without_reallocating() {
        let mut pool = IndexPool::new(4);
        let free_cap = pool.free.capacity();
        assert_eq!(pool.available(), 4);
        assert_eq!(pool.in_use(), 0);

        assert_eq!(pool.acquire(), Some(0));
        assert_eq!(pool.acquire(), Some(1));
        assert_eq!(pool.acquire(), Some(2));
        assert_eq!(pool.acquire(), Some(3));
        assert_eq!(pool.acquire(), None);
        assert_eq!(pool.available(), 0);
        assert_eq!(pool.in_use(), 4);

        assert!(pool.release(1));
        assert!(pool.release(3));
        assert_eq!(pool.available(), 2);
        assert_eq!(pool.in_use(), 2);
        assert!(!pool.is_in_use(1));
        assert!(pool.is_in_use(2));

        assert_eq!(pool.acquire(), Some(3));
        assert_eq!(pool.acquire(), Some(1));
        assert_eq!(pool.acquire(), None);
        assert_eq!(pool.free.capacity(), free_cap);
    }

    #[test]
    fn double_release_and_out_of_bounds_release_are_refused() {
        let mut pool = IndexPool::new(3);
        let a = pool.acquire().unwrap();
        assert_eq!(a, 0);

        // Out of bounds and already-free releases are refused.
        assert!(!pool.release(3));
        assert!(!pool.release(usize::MAX));
        assert!(!pool.release(1));

        // First release succeeds; second release of the same index is refused.
        assert!(pool.release(0));
        assert!(!pool.release(0));
        assert_eq!(pool.available(), 3);
        assert_eq!(pool.in_use(), 0);
    }

    #[test]
    fn bitset_word_boundaries_work_across_64_and_65_slots() {
        for cap in [64, 65, 128, 129] {
            let mut pool = IndexPool::new(cap);
            for expected in 0..cap {
                let got = pool.acquire().unwrap();
                assert_eq!(got, expected);
                assert!(pool.is_in_use(got));
            }
            assert_eq!(pool.acquire(), None);
            assert!(!pool.is_in_use(cap));

            for idx in (0..cap).rev() {
                assert!(pool.release(idx));
                assert!(!pool.release(idx));
                assert!(!pool.is_in_use(idx));
            }
            assert_eq!(pool.available(), cap);
            assert_eq!(pool.in_use(), 0);

            // Acquire a few, then reset restores ascending order.
            assert_eq!(pool.acquire(), Some(0));
            assert_eq!(pool.acquire(), Some(1));
            pool.reset();
            assert_eq!(pool.available(), cap);
            assert_eq!(pool.in_use(), 0);
            assert!(!pool.is_in_use(0));
            assert_eq!(pool.acquire(), Some(0));
        }
    }
}
