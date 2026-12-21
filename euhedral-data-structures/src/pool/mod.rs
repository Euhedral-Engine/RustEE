//! Bounded, lock-free object pools ([`SinglePool`], [`SharedPool`]), a weak return handle
//! ([`PoolRecycler`]), an auto-recycling `Box` guard ([`Pooled`]), a lock-free dense `u32`
//! free-index stack ([`FreeIndexStack`]), and a lock-free per-class `u64` pool
//! ([`SizeClassPool`]). Thread safe: any thread may return items; [`SinglePool`] checks out from
//! its owner only, while [`SharedPool`], [`FreeIndexStack`], and [`SizeClassPool`] allow
//! concurrent checkout and return from any thread.

#![forbid(unsafe_code)]

mod capacity;
pub mod free_index_stack;
mod object;
mod pooled;
mod queue_boundary;
mod recycler;
mod return_drop;
mod return_gate;
pub mod size_class_pool;

pub use capacity::{MAX_CAPACITY, PoolCapacityError};
pub use free_index_stack::{FreeIndexStack, FreeIndexStackCapacityError};
pub use object::{DEFAULT_CAPACITY, MAX_BATCH, SharedPool, SinglePool};
pub use pooled::Pooled;
pub use recycler::PoolRecycler;
pub use size_class_pool::{SizeClassPool, SizeClassPoolCapacityError};

const EMPTY_INDEX: u32 = u32::MAX;

#[inline]
const fn pack_tagged(tag: u32, idx: u32) -> u64 {
    ((tag as u64) << 32) | (idx as u64)
}

#[inline]
const fn unpack_tagged(packed: u64) -> (u32, u32) {
    ((packed >> 32) as u32, packed as u32)
}

use std::error::Error;
use std::fmt;
use std::ops::{Deref, DerefMut};

#[cfg(all(test, not(loom)))]
use self::capacity::validate_capacity;
use self::object::CheckoutBuffer;
use self::recycler::ReturnOwner;
use self::return_drop::{Reset, recycle_outcome};

impl fmt::Display for PoolCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested == 0 {
            write!(
                f,
                "pool capacity must be at least 1, got {}",
                self.requested
            )
        } else {
            write!(
                f,
                "pool capacity {} rounds above maximum bounded pool capacity {}",
                self.requested, MAX_CAPACITY
            )
        }
    }
}

impl Error for PoolCapacityError {}

impl<T> Drop for ReturnOwner<T> {
    fn drop(&mut self) {
        self.close();
    }
}

impl<T> Drop for CheckoutBuffer<T> {
    fn drop(&mut self) {
        self.discard();
    }
}

impl<T> SinglePool<T> {
    /// Returns `item` directly to the return queue, or drops `item` and returns `false` if the
    /// return queue is full.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }
}

impl<T> SinglePool<Box<T>> {
    /// Checks out a recycled `Box<T>` wrapped in [`Pooled<T>`] so `reset` runs before it returns to
    /// this pool on drop.
    #[inline]
    pub fn take_pooled(&mut self, reset: fn(&mut T)) -> Option<Pooled<T>> {
        self.take_with_reset(Reset(reset))
    }

    /// Checks out a recycled `Box<T>` or boxes `init()`, wrapping it in [`Pooled<T>`] with `reset`.
    #[inline]
    pub fn get_or_create_pooled(
        &mut self,
        init: impl FnOnce() -> T,
        reset: fn(&mut T),
    ) -> Pooled<T> {
        self.get_or_create_with_reset(init, Reset(reset))
    }
}

impl<T> Default for SinglePool<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> fmt::Debug for SinglePool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SinglePool")
            .field("capacity", &self.capacity())
            .finish()
    }
}

impl<T> SharedPool<T> {
    /// Returns `item` directly to the pool, or drops `item` and returns `false` if the pool is
    /// full.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }
}

impl<T> SharedPool<Box<T>> {
    /// Checks out a recycled `Box<T>` wrapped in [`Pooled<T>`] so `reset` runs before it returns to
    /// this pool on drop.
    #[inline]
    pub fn take_pooled(&self, reset: fn(&mut T)) -> Option<Pooled<T>> {
        self.take_with_reset(Reset(reset))
    }

    /// Checks out a recycled `Box<T>` or boxes `init()`, wrapping it in [`Pooled<T>`] with `reset`.
    #[inline]
    pub fn get_or_create_pooled(&self, init: impl FnOnce() -> T, reset: fn(&mut T)) -> Pooled<T> {
        self.get_or_create_with_reset(init, Reset(reset))
    }
}

impl<T> Default for SharedPool<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> fmt::Debug for SharedPool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedPool")
            .field("capacity", &self.capacity())
            .finish()
    }
}

impl<T> PoolRecycler<T> {
    /// Returns `item` to the pool, or drops `item` and returns `false` when the pool is full or
    /// has been dropped.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }
}

impl<T> Clone for PoolRecycler<T> {
    #[inline]
    fn clone(&self) -> Self {
        self.clone_handle()
    }
}

impl<T> fmt::Debug for PoolRecycler<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PoolRecycler").finish_non_exhaustive()
    }
}

impl<T> Pooled<T> {
    /// Wraps a box so its reset callback runs before the box returns to the pool.
    #[inline]
    pub fn new(value: Box<T>, recycler: PoolRecycler<Box<T>>, reset: fn(&mut T)) -> Self {
        Self::with_reset(value, recycler, Reset(reset))
    }
}

impl<T> Deref for Pooled<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.value_ref()
    }
}

impl<T> DerefMut for Pooled<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.value_mut()
    }
}

impl<T> AsRef<T> for Pooled<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        self
    }
}

impl<T> AsMut<T> for Pooled<T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        self
    }
}

impl<T: fmt::Debug> fmt::Debug for Pooled<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Pooled").field(&**self).finish()
    }
}

impl<T> Drop for Pooled<T> {
    fn drop(&mut self) {
        self.return_on_drop();
    }
}

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/pool.rs"]
mod tests;
