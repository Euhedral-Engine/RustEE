//! Lock-free, fixed-capacity dense `u32` free-index stack with double-push refusal.
//!
//! Thread safe: [`FreeIndexStack`] is `Send + Sync`, and [`pop`](FreeIndexStack::pop) and
//! [`push`](FreeIndexStack::push) may be called concurrently from any thread.

use std::alloc::Layout;
use std::error::Error;
use std::fmt;
use std::sync::atomic::AtomicU64;

use crate::atomics::CachePadded;

use super::super::EMPTY_INDEX;
use super::super::banked_lifo::{BankedLifo, LifoHead, StorageError};
use super::{Bitmap, Word, words_for};

const _: () = assert!(size_of::<Word>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<Word>() == align_of::<AtomicU64>());

/// Error returned when [`FreeIndexStack::new_full`] or [`FreeIndexStack::new_empty`] receives a
/// capacity above [`FreeIndexStack::MAX_CAPACITY`] or cannot reserve the required storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeIndexStackCapacityError {
    /// The rejected capacity argument.
    pub requested: u32,
}

impl fmt::Display for FreeIndexStackCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested > FreeIndexStack::MAX_CAPACITY {
            write!(
                f,
                "free-index stack capacity {} exceeds maximum {}",
                self.requested,
                FreeIndexStack::MAX_CAPACITY
            )
        } else if BankedLifo::checked_lengths(self.requested).is_err() {
            write!(
                f,
                "cannot fit storage for {} free indices on this target",
                self.requested
            )
        } else {
            write!(
                f,
                "cannot reserve storage for {} free indices",
                self.requested
            )
        }
    }
}

impl Error for FreeIndexStackCapacityError {}

/// Lock-free, fixed-capacity LIFO stack of dense `u32` indices in `0..capacity`.
///
/// Reserves storage at construction and performs zero heap allocations on [`pop`](Self::pop) or
/// [`push`](Self::push). Duplicate pushes of already-free indices and out-of-bounds indices are
/// refused with `false` without corrupting the stack.
///
/// Thread safe (`Send + Sync`).
pub struct FreeIndexStack {
    head: CachePadded<LifoHead>,
    lifo: BankedLifo,
    in_use: Bitmap,
}

impl FreeIndexStack {
    /// Largest logical index count supported by the stack.
    pub const MAX_CAPACITY: u32 = EMPTY_INDEX - 1;

    /// Creates a stack containing indices `0..capacity` in ascending order (`0` pops first).
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    pub fn new_full(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        Self::new(capacity, true)
    }

    /// Creates an empty stack with all indices `0..capacity` marked checked out so callers may
    /// [`push`](Self::push) each index as it becomes free.
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    pub fn new_empty(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        Self::new(capacity, false)
    }

    fn new(capacity: u32, full: bool) -> Result<Self, FreeIndexStackCapacityError> {
        let rejected = FreeIndexStackCapacityError {
            requested: capacity,
        };
        if capacity > Self::MAX_CAPACITY {
            return Err(rejected);
        }
        Self::allocate(capacity, full).map_err(|_| rejected)
    }

    fn allocate(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let len = usize::try_from(capacity).map_err(|_| StorageError)?;
        let words = words_for(len);
        Layout::array::<Word>(words).map_err(|_| StorageError)?;
        let lifo = BankedLifo::new(capacity, full)?;
        let head = CachePadded::new(lifo.head(full));
        let in_use = Bitmap::allocate(capacity, len, words, full)?;
        Ok(Self { head, lifo, in_use })
    }

    /// Pops one free index in LIFO order, or returns `None` if the stack is empty.
    #[inline]
    pub fn pop(&self) -> Option<u32> {
        let idx = self.lifo.pop(&self.head)?;
        self.in_use.check_out(idx);
        Some(idx)
    }

    /// Returns `idx` to the stack.
    ///
    /// Returns `true` if `idx` was checked out and is now available to [`pop`](Self::pop), or
    /// `false` without mutating the stack if `idx >= capacity` or `idx` is already free.
    #[inline]
    pub fn push(&self, idx: u32) -> bool {
        if !self.in_use.try_return(idx) {
            return false;
        }
        self.lifo.push(&self.head, idx);
        true
    }

    /// Returns the fixed capacity of the stack.
    #[inline]
    pub fn capacity(&self) -> u32 {
        self.in_use.capacity()
    }

    /// Returns `true` if no free index is currently available.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.lifo.is_empty(&self.head)
    }
}

impl fmt::Debug for FreeIndexStack {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FreeIndexStack")
            .field("capacity", &self.capacity())
            .field("is_empty", &self.is_empty())
            .finish()
    }
}
