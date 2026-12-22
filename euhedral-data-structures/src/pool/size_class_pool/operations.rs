use std::error::Error;
use std::fmt;
use std::mem::size_of;
use std::sync::atomic::AtomicU64;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;

use super::{BankedLifo, EMPTY_INDEX, SizeClassPool, SizeClassPoolCapacityError};

const _: () = assert!(size_of::<PAtomicWeakU64>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<PAtomicWeakU64>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<[AtomicU64; 2]>() == 16);

impl fmt::Display for SizeClassPoolCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested == 0 {
            write!(f, "size-class pool max_entries must be at least 1, got 0")
        } else if self.requested > SizeClassPool::<0>::MAX_ENTRIES {
            write!(
                f,
                "size-class pool max_entries {} exceeds maximum {}",
                self.requested,
                SizeClassPool::<0>::MAX_ENTRIES
            )
        } else if BankedLifo::checked_lengths(self.requested as u32).is_err() {
            write!(
                f,
                "cannot fit storage for {} size-class entries on this target",
                self.requested
            )
        } else {
            write!(
                f,
                "cannot reserve storage for {} size-class entries",
                self.requested
            )
        }
    }
}

impl Error for SizeClassPoolCapacityError {}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Creates an empty pool capped at [`DEFAULT_MAX_ENTRIES`](Self::DEFAULT_MAX_ENTRIES) entries.
    ///
    /// Allocates storage for all entries at construction.
    pub fn new() -> Self {
        Self::with_max_entries(Self::DEFAULT_MAX_ENTRIES)
            .unwrap_or_else(|error| panic!("cannot construct the default size-class pool: {error}"))
    }

    /// Pushes `value` onto `class` in LIFO order.
    ///
    /// Returns `Err(value)` untouched if `class >= CLASSES` or the pool is at
    /// [`max_entries`](Self::max_entries). Capacity includes slots reserved by in-flight pushes.
    #[inline]
    pub fn push(&self, class: usize, value: u64) -> Result<(), u64> {
        let idx = self.slots.acquire::<CLASSES>(class, value)?;
        self.publish(class, idx, value);
        Ok(())
    }

    #[inline]
    pub(super) fn publish(&self, class: usize, idx: u32, value: u64) {
        self.slots.write(idx, value);
        self.lifo.push(self.class_head(class), idx);
    }

    /// Pops one value from `class` in LIFO order, or returns `None` if `class >= CLASSES` or the
    /// class is empty.
    #[inline]
    pub fn pop(&self, class: usize) -> Option<u64> {
        let head = self.find_class_head(class)?;
        let idx = self.lifo.pop(head)?;
        let value = self.slots.read(idx);
        self.return_next_slot(idx);
        Some(value)
    }

    /// Detaches all values currently in `class` and passes each one (LIFO order) to `f`.
    ///
    /// Does nothing if `class >= CLASSES` or the class is empty. If `f` panics, any remaining
    /// detached entries are still recycled before unwinding.
    pub fn drain_class(&self, class: usize, mut f: impl FnMut(u64)) {
        let Some(head) = self.find_class_head(class) else {
            return;
        };
        let mut guard = DrainGuard {
            pool: self,
            next: self.lifo.detach(head),
        };
        while guard.next != EMPTY_INDEX {
            let idx = guard.next;
            let value = self.slots.read(idx);
            guard.next = self.lifo.successor(idx);
            self.slots.release(idx);
            f(value);
        }
    }
}

struct DrainGuard<'a, const CLASSES: usize> {
    pool: &'a SizeClassPool<CLASSES>,
    next: u32,
}

impl<const CLASSES: usize> Drop for DrainGuard<'_, CLASSES> {
    fn drop(&mut self) {
        let mut idx = self.next;
        while idx != EMPTY_INDEX {
            let next = self.pool.lifo.successor(idx);
            self.pool.slots.release(idx);
            idx = next;
        }
    }
}

impl<const CLASSES: usize> Default for SizeClassPool<CLASSES> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CLASSES: usize> fmt::Debug for SizeClassPool<CLASSES> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SizeClassPool")
            .field("classes", &CLASSES)
            .field("max_entries", &self.max_entries())
            .finish_non_exhaustive()
    }
}
