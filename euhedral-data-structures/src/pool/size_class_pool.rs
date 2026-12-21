//! Lock-free, fixed-capacity per-class `u64` value pool.
//!
//! Thread safe: [`SizeClassPool`] is `Send + Sync`, and [`push`](SizeClassPool::push),
//! [`pop`](SizeClassPool::pop), and [`drain_class`](SizeClassPool::drain_class) may be called
//! concurrently from any thread.

use std::alloc::Layout;
use std::array;
use std::error::Error;
use std::fmt;
use std::mem::size_of;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::atomics::CachePadded;

use super::EMPTY_INDEX;
use super::banked_lifo::{BankedLifo, LifoHead, StorageError, allocate};
use available_slots::AvailableSlots;

mod available_slots;

const fn max_supported_entries() -> usize {
    // Preserve the public limit based on two words of per-entry storage.
    let max_by_layout = (isize::MAX as usize) / size_of::<[AtomicU64; 2]>();
    let max_by_index = (EMPTY_INDEX - 1) as usize;
    if max_by_layout < max_by_index {
        max_by_layout
    } else {
        max_by_index
    }
}

/// Error returned when [`SizeClassPool::with_max_entries`] receives zero or a limit above
/// [`SizeClassPool::MAX_ENTRIES`], or when the required storage cannot be reserved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeClassPoolCapacityError {
    /// The rejected `max_entries` argument.
    pub requested: usize,
}

impl fmt::Display for SizeClassPoolCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested == 0 {
            write!(f, "size-class pool max_entries must be at least 1, got 0")
        } else if self.requested > max_supported_entries() {
            write!(
                f,
                "size-class pool max_entries {} exceeds maximum {}",
                self.requested,
                max_supported_entries()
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

/// Lock-free, per-class LIFO pool of `u64` values across `CLASSES` size classes.
///
/// Construction allocates storage for the total entry limit across all classes. Push, pop, and
/// drain use that storage without allocating.
///
/// Thread safe (`Send + Sync`).
pub struct SizeClassPool<const CLASSES: usize> {
    heads: [CachePadded<LifoHead>; CLASSES],
    lifo: BankedLifo,
    available: AvailableSlots,
    values: Vec<AtomicU64>,
}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Default total entry capacity for [`new`](Self::new) and [`Default::default`].
    pub const DEFAULT_MAX_ENTRIES: usize = 65_536;

    /// Maximum logical entry capacity supported by [`with_max_entries`](Self::with_max_entries).
    pub const MAX_ENTRIES: usize = max_supported_entries();

    /// Creates an empty pool capped at [`DEFAULT_MAX_ENTRIES`](Self::DEFAULT_MAX_ENTRIES) entries.
    ///
    /// Allocates storage for all entries at construction.
    pub fn new() -> Self {
        Self::with_max_entries(Self::DEFAULT_MAX_ENTRIES)
            .unwrap_or_else(|error| panic!("cannot construct the default size-class pool: {error}"))
    }

    /// Creates an empty pool capped at `max_entries` total stored values across all classes.
    ///
    /// Allocates storage for all entries at construction.
    ///
    /// # Errors
    ///
    /// Returns [`SizeClassPoolCapacityError`] when `max_entries == 0` or
    /// `max_entries > Self::MAX_ENTRIES`, or the required storage cannot be reserved.
    pub fn with_max_entries(max_entries: usize) -> Result<Self, SizeClassPoolCapacityError> {
        let rejected = SizeClassPoolCapacityError {
            requested: max_entries,
        };
        if max_entries == 0 || max_entries > Self::MAX_ENTRIES {
            return Err(rejected);
        }
        Self::allocate(max_entries).map_err(|_| rejected)
    }

    fn allocate(max_entries: usize) -> Result<Self, StorageError> {
        Layout::array::<AtomicU64>(max_entries).map_err(|_| StorageError)?;
        AvailableSlots::check_layout(max_entries as u32)?;
        let lifo = BankedLifo::new(max_entries as u32, false)?;
        let heads = array::from_fn(|_| CachePadded::new(lifo.head(false)));
        let available = AvailableSlots::try_new(max_entries as u32)?;
        let values = allocate(max_entries, |_| AtomicU64::new(0))?;
        Ok(Self {
            heads,
            lifo,
            available,
            values,
        })
    }

    /// Pushes `value` onto `class` in LIFO order.
    ///
    /// Returns `Err(value)` untouched if `class >= CLASSES` or the pool is at
    /// [`max_entries`](Self::max_entries). Capacity includes slots reserved by in-flight pushes.
    #[inline]
    pub fn push(&self, class: usize, value: u64) -> Result<(), u64> {
        let idx = self.available.acquire_for_class::<CLASSES>(class, value)?;
        self.publish(class, idx, value);
        Ok(())
    }

    #[inline]
    fn publish(&self, class: usize, idx: u32, value: u64) {
        self.values[idx as usize].store(value, Ordering::Relaxed);
        self.lifo.push(&self.heads[class], idx);
    }

    /// Pops one value from `class` in LIFO order, or returns `None` if `class >= CLASSES` or the
    /// class is empty.
    #[inline]
    pub fn pop(&self, class: usize) -> Option<u64> {
        let head = self.heads.get(class)?;
        let idx = self.lifo.pop(head)?;
        let value = self.values[idx as usize].load(Ordering::Relaxed);
        self.available.release(idx);
        Some(value)
    }

    /// Detaches all values currently in `class` and passes each one (LIFO order) to `f`.
    ///
    /// Does nothing if `class >= CLASSES` or the class is empty. If `f` panics, any remaining
    /// detached entries are still recycled before unwinding.
    pub fn drain_class(&self, class: usize, mut f: impl FnMut(u64)) {
        let Some(head) = self.heads.get(class) else {
            return;
        };
        let mut guard = DrainGuard {
            pool: self,
            next: self.lifo.detach(head),
        };
        while guard.next != EMPTY_INDEX {
            let idx = guard.next;
            let value = self.values[idx as usize].load(Ordering::Relaxed);
            guard.next = self.lifo.successor(idx);
            self.available.release(idx);
            f(value);
        }
    }

    /// Returns the compile-time number of classes (`CLASSES`).
    #[inline]
    pub fn classes(&self) -> usize {
        CLASSES
    }

    /// Returns the maximum total number of stored entries across all classes.
    #[inline]
    pub fn max_entries(&self) -> usize {
        self.values.len()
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
            self.pool.available.release(idx);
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

#[cfg(test)]
#[path = "../../tests/unit/pool/size_class_pool.rs"]
mod tests;
