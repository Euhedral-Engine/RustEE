//! Bounded, lock-free object pools, weak return handles, and auto-recycling smart pointers.
//!
//! [`SinglePool<T>`] serves a single owner (`&mut self` checkout) using a preallocated local batch
//! buffer in front of a bounded [`MpscQueue<T>`] return queue so steady-state checkouts pop from a
//! plain `Vec<T>` and only touch shared atomics once per drained batch.
//!
//! [`SharedPool<T>`] serves concurrent callers (`&self` checkout) over a bounded [`MpmcQueue<T>`],
//! retrying [`Consumer::poll`] up to [`TAKE_TRIES`] times while the queue reports remaining items so
//! a contended consumer try-lock or an in-flight producer publication retries rather than allocating
//! a fresh object.
//!
//! Items return from any thread through [`PoolRecycler<T>`], which holds only a weak reference to
//! the return queue's producer. Returning an item to a full or dropped pool drops the item and
//! reports `false` without waiting or panicking.
//!
//! [`Pooled<T>`] wraps a `Box<T>` together with its [`PoolRecycler<Box<T>>`] and a `fn(&mut T)`
//! reset hook so dropping the guard resets and recycles the boxed allocation in place with zero
//! steady-state heap allocations. Because [`Pooled<T>`] stores a plain `Box<T>` rather than a raw
//! frame pointer, it is automatically `Send` when `T: Send` and `Sync` when `T: Send + Sync`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;
use std::mem::forget;
use std::ops::{Deref, DerefMut};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, Weak};
use std::thread::panicking;

use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{Consumer, MpmcQueue, MpscQueue, Multi, Producer, Single};

/// Default bounded capacity for [`SinglePool::new`] and [`SharedPool::new`].
pub const DEFAULT_CAPACITY: usize = 8_192;

/// Maximum batch drained from [`SinglePool`]'s return queue into its local checkout buffer per
/// refill.
pub const MAX_BATCH: usize = 256;

/// Maximum poll attempts [`SharedPool::take`] makes while the return queue is non-empty before
/// treating an unpollable head as unavailable.
pub const TAKE_TRIES: usize = 1 << 16;

/// Largest power-of-two capacity supported by [`SinglePool::with_capacity`] and
/// [`SharedPool::with_capacity`].
pub const MAX_CAPACITY: usize = (MAX_SIZE / 2) as usize;

/// Error returned when `with_capacity` receives zero or a capacity whose power-of-two ring exceeds
/// [`MAX_SIZE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolCapacityError {
    /// The rejected capacity argument passed to `with_capacity`.
    pub requested: usize,
}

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

#[inline]
fn validate_capacity(requested: usize) -> Result<usize, PoolCapacityError> {
    if requested == 0 {
        return Err(PoolCapacityError { requested });
    }
    let Some(capacity) = requested.checked_next_power_of_two() else {
        return Err(PoolCapacityError { requested });
    };
    // A bounded queue allocates one spare ring slot (`round_chunk_size(capacity + 1)`) and requires
    // `(capacity as u64) < MAX_SIZE`, so `capacity >= MAX_SIZE` would exceed `MAX_SIZE`.
    if (capacity as u64) >= MAX_SIZE {
        return Err(PoolCapacityError { requested });
    }
    Ok(capacity)
}

#[cold]
fn drop_quietly<U>(value: U) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(move || drop(value)))
        && let Err(secondary) = catch_unwind(AssertUnwindSafe(move || drop(payload)))
    {
        forget(secondary);
    }
}

#[inline]
fn recycle_outcome<T>(result: Result<(), T>) -> bool {
    match result {
        Ok(()) => true,
        Err(rejected) => {
            if panicking() {
                drop_quietly(rejected);
            } else {
                drop(rejected);
            }
            false
        }
    }
}

/// Single-consumer bounded object pool (`&mut self` checkout, multi-producer return).
///
/// Checkout pops from an owner-local `Vec<T>` and drains up to `capacity.min(MAX_BATCH)` returned
/// items at a time from a bounded [`MpscQueue<T>`] when the local buffer is empty. Any thread may
/// return items through [`recycle`](Self::recycle) or a cloned [`PoolRecycler<T>`].
pub struct SinglePool<T> {
    consumer: Consumer<T, Single>,
    producer: Arc<Producer<T, Multi>>,
    buffer: Vec<T>,
    batch: usize,
    capacity: usize,
    total_recycled: u64,
}

impl<T> SinglePool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_CAPACITY).expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool whose return queue holds `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if `requested == 0`, `requested.checked_next_power_of_two()`
    /// overflows `usize`, or the rounded capacity requires a bounded queue ring above [`MAX_SIZE`].
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        let capacity = validate_capacity(requested)?;
        let queue = MpscQueue::bounded(capacity);
        let batch = capacity.min(MAX_BATCH);
        Ok(Self {
            consumer: queue.consumer(),
            producer: Arc::new(queue.producer()),
            buffer: Vec::with_capacity(batch),
            batch,
            capacity,
            total_recycled: 0,
        })
    }

    /// Maximum items the return queue holds before excess returns are dropped.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returned items currently sitting in the owner-local checkout buffer.
    #[inline]
    pub fn buffered(&self) -> usize {
        self.buffer.len()
    }

    /// Returned items currently waiting in the shared MPSC return queue (including reserved slots
    /// whose producer has not yet finished publishing).
    #[inline]
    pub fn queued(&self) -> u64 {
        self.consumer.size_long()
    }

    /// Total items drained from the return queue into the owner-local checkout buffer so far.
    #[inline]
    pub fn total_recycled(&self) -> u64 {
        self.total_recycled
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        PoolRecycler {
            producer: Arc::downgrade(&self.producer),
        }
    }

    /// Attempts to return `item` directly to the return queue, returning `Err(item)` untouched
    /// when the return queue is full.
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        self.producer.offer(item)
    }

    /// Returns `item` directly to the return queue, or drops `item` and returns `false` if the
    /// return queue is full.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }

    /// Checks out one recycled item if available, refilling the local buffer from the return queue
    /// when needed.
    #[inline]
    pub fn take(&mut self) -> Option<T> {
        if let Some(item) = self.buffer.pop() {
            return Some(item);
        }
        self.refill_and_pop()
    }

    #[cold]
    fn refill_and_pop(&mut self) -> Option<T> {
        let buffer = &mut self.buffer;
        let drained = self
            .consumer
            .drain(|item| buffer.push(item), self.batch as u64);
        self.total_recycled = self.total_recycled.saturating_add(drained);
        self.buffer.pop()
    }

    /// Checks out a recycled item or constructs a fresh one with `init` when the pool is empty.
    #[inline]
    pub fn get_or_create(&mut self, init: impl FnOnce() -> T) -> T {
        match self.take() {
            Some(item) => item,
            None => init(),
        }
    }

    /// Drops all buffered and published queued items. The pool remains usable at the same capacity.
    pub fn clear(&mut self) {
        self.buffer.clear();
        self.consumer.clear();
    }
}

impl<T> SinglePool<Box<T>> {
    /// Checks out a recycled `Box<T>` wrapped in [`Pooled<T>`] so `reset` runs before it returns to
    /// this pool on drop.
    #[inline]
    pub fn take_pooled(&mut self, reset: fn(&mut T)) -> Option<Pooled<T>> {
        let boxed = self.take()?;
        Some(Pooled::new(boxed, self.recycler(), reset))
    }

    /// Checks out a recycled `Box<T>` or boxes `init()`, wrapping it in [`Pooled<T>`] with `reset`.
    #[inline]
    pub fn get_or_create_pooled(
        &mut self,
        init: impl FnOnce() -> T,
        reset: fn(&mut T),
    ) -> Pooled<T> {
        let boxed = match self.take() {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        Pooled::new(boxed, self.recycler(), reset)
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
            .field("capacity", &self.capacity)
            .field("buffered", &self.buffer.len())
            .field("queued", &self.consumer.size_long())
            .field("total_recycled", &self.total_recycled)
            .finish()
    }
}

/// Multi-consumer bounded object pool (`&self` checkout and return from any thread).
///
/// Backed by a bounded [`MpmcQueue<T>`]. When [`take`](Self::take) loses the consumer try-lock or
/// encounters an in-flight producer slot, it retries [`Consumer::poll`] up to [`TAKE_TRIES`] times
/// while the queue remains non-empty before giving up and returning `None`.
pub struct SharedPool<T> {
    consumer: Consumer<T, Multi>,
    producer: Arc<Producer<T, Multi>>,
    capacity: usize,
}

impl<T> SharedPool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_CAPACITY).expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool holding `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if `requested == 0`, `requested.checked_next_power_of_two()`
    /// overflows `usize`, or the rounded capacity requires a bounded queue ring above [`MAX_SIZE`].
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        let capacity = validate_capacity(requested)?;
        let queue = MpmcQueue::bounded(capacity);
        Ok(Self {
            consumer: queue.consumer(),
            producer: Arc::new(queue.producer()),
            capacity,
        })
    }

    /// Maximum items the pool holds before excess returns are dropped.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Items currently in the MPMC queue (including reserved slots whose producer has not yet
    /// finished publishing).
    #[inline]
    pub fn queued(&self) -> u64 {
        self.consumer.size_long()
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        PoolRecycler {
            producer: Arc::downgrade(&self.producer),
        }
    }

    /// Attempts to return `item` directly to the pool, returning `Err(item)` untouched when the
    /// pool is full.
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        self.producer.offer(item)
    }

    /// Returns `item` directly to the pool, or drops `item` and returns `false` if the pool is
    /// full.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }

    /// Checks out one recycled item if available, retrying up to [`TAKE_TRIES`] times while the
    /// queue reports remaining items.
    #[inline]
    pub fn take(&self) -> Option<T> {
        if let Some(item) = self.consumer.poll() {
            return Some(item);
        }
        if self.consumer.is_empty() {
            return None;
        }
        self.take_contended()
    }

    #[cold]
    fn take_contended(&self) -> Option<T> {
        for _ in 1..TAKE_TRIES {
            if let Some(item) = self.consumer.poll() {
                return Some(item);
            }
            if self.consumer.is_empty() {
                return None;
            }
        }
        None
    }

    /// Checks out a recycled item or constructs a fresh one with `init` when none is available.
    #[inline]
    pub fn get_or_create(&self, init: impl FnOnce() -> T) -> T {
        match self.take() {
            Some(item) => item,
            None => init(),
        }
    }

    /// Cold lifecycle operation that acquires the consumer lock and drops all published items.
    pub fn clear(&self) {
        self.consumer.clear();
    }
}

impl<T> SharedPool<Box<T>> {
    /// Checks out a recycled `Box<T>` wrapped in [`Pooled<T>`] so `reset` runs before it returns to
    /// this pool on drop.
    #[inline]
    pub fn take_pooled(&self, reset: fn(&mut T)) -> Option<Pooled<T>> {
        let boxed = self.take()?;
        Some(Pooled::new(boxed, self.recycler(), reset))
    }

    /// Checks out a recycled `Box<T>` or boxes `init()`, wrapping it in [`Pooled<T>`] with `reset`.
    #[inline]
    pub fn get_or_create_pooled(&self, init: impl FnOnce() -> T, reset: fn(&mut T)) -> Pooled<T> {
        let boxed = match self.take() {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        Pooled::new(boxed, self.recycler(), reset)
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
            .field("capacity", &self.capacity)
            .field("queued", &self.consumer.size_long())
            .finish()
    }
}

/// Weak handle for returning items to a [`SinglePool`] or [`SharedPool`] from any thread.
///
/// Holding a `PoolRecycler<T>` does not keep the pool alive. When the pool has been dropped or is
/// at capacity, [`recycle`](Self::recycle) drops the item and returns `false`.
pub struct PoolRecycler<T> {
    producer: Weak<Producer<T, Multi>>,
}

impl<T> PoolRecycler<T> {
    /// Attempts to return `item` to the pool, returning `Err(item)` untouched when the pool is
    /// full or has been dropped.
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        match self.producer.upgrade() {
            Some(producer) => producer.offer(item),
            None => Err(item),
        }
    }

    /// Returns `item` to the pool, or drops `item` and returns `false` when the pool is full or
    /// has been dropped.
    #[inline]
    pub fn recycle(&self, item: T) -> bool {
        recycle_outcome(self.try_recycle(item))
    }

    /// Reports whether the target pool is still alive.
    #[inline]
    pub fn is_alive(&self) -> bool {
        self.producer.strong_count() > 0
    }

    /// Reports whether `self` and `other` target the same pool instance.
    #[inline]
    pub fn same_pool(&self, other: &Self) -> bool {
        Weak::ptr_eq(&self.producer, &other.producer)
    }
}

impl<T> Clone for PoolRecycler<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            producer: Weak::clone(&self.producer),
        }
    }
}

impl<T> fmt::Debug for PoolRecycler<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PoolRecycler")
            .field("alive", &self.is_alive())
            .finish()
    }
}

/// Owned `Box<T>` smart pointer that resets and returns its allocation to a pool on drop.
///
/// `Pooled<T>` is `Send` when `T: Send` and `Sync` when `T: Send + Sync`, while remaining `!Sync`
/// when `T` is `!Sync`:
///
/// ```compile_fail
/// use std::cell::Cell;
/// use euhedral_data_structures::pool::Pooled;
///
/// fn require_sync<U: Sync>() {}
/// require_sync::<Pooled<Cell<u64>>>();
/// ```
///
/// If `reset` panics during [`recycle`](Self::recycle) or [`Drop`], the `Box<T>` is dropped without
/// returning a partially reset object to the pool.
pub struct Pooled<T> {
    value: Option<Box<T>>,
    recycler: PoolRecycler<Box<T>>,
    reset: fn(&mut T),
}

impl<T> Pooled<T> {
    /// Wraps `value` so dropping the returned handle runs `reset(&mut *value)` and recycles the box
    /// through `recycler`.
    #[inline]
    pub fn new(value: Box<T>, recycler: PoolRecycler<Box<T>>, reset: fn(&mut T)) -> Self {
        Self {
            value: Some(value),
            recycler,
            reset,
        }
    }

    /// Detaches and returns the inner `Box<T>` without calling `reset` or returning it to the pool.
    #[inline]
    pub fn into_box(mut self) -> Box<T> {
        self.value
            .take()
            .expect("Pooled holds a value until consumed or dropped")
    }

    /// Resets the value and returns the box to the pool immediately, reporting whether the pool
    /// accepted it.
    ///
    /// # Panics
    ///
    /// Propagates any panic thrown by `reset` (when not already unwinding) after quietly dropping
    /// the `Box<T>` without recycling it.
    #[inline]
    pub fn recycle(mut self) -> bool {
        let mut boxed = self
            .value
            .take()
            .expect("Pooled holds a value until consumed or dropped");
        let reset = self.reset;
        match catch_unwind(AssertUnwindSafe(|| reset(&mut boxed))) {
            Ok(()) => self.recycler.recycle(boxed),
            Err(panic) => {
                drop_quietly(boxed);
                if panicking() {
                    drop_quietly(panic);
                    false
                } else {
                    resume_unwind(panic)
                }
            }
        }
    }
}

impl<T> Deref for Pooled<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.value
            .as_deref()
            .expect("Pooled holds a value until consumed or dropped")
    }
}

impl<T> DerefMut for Pooled<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.value
            .as_deref_mut()
            .expect("Pooled holds a value until consumed or dropped")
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
        let Some(mut boxed) = self.value.take() else {
            return;
        };
        let reset = self.reset;
        match catch_unwind(AssertUnwindSafe(|| reset(&mut boxed))) {
            Ok(()) => {
                let _ = self.recycler.recycle(boxed);
            }
            Err(panic) => {
                drop_quietly(boxed);
                if panicking() {
                    drop_quietly(panic);
                } else {
                    resume_unwind(panic);
                }
            }
        }
    }
}

/// Compiles and runs the examples in the module README as doctests.
#[cfg(doctest)]
#[doc = include_str!("README.md")]
struct ReadmeDoctests;

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

    #[test]
    fn validate_capacity_exact_boundaries() {
        assert_eq!(
            validate_capacity(0),
            Err(PoolCapacityError { requested: 0 })
        );
        assert_eq!(validate_capacity(1), Ok(1));
        assert_eq!(validate_capacity(MAX_CAPACITY - 1), Ok(MAX_CAPACITY));
        assert_eq!(validate_capacity(MAX_CAPACITY), Ok(MAX_CAPACITY));
        assert_eq!(
            validate_capacity(MAX_CAPACITY + 1),
            Err(PoolCapacityError {
                requested: MAX_CAPACITY + 1,
            })
        );
        let max_ring = usize::try_from(MAX_SIZE).unwrap();
        assert_eq!(
            validate_capacity(max_ring - 1),
            Err(PoolCapacityError {
                requested: max_ring - 1,
            })
        );
        assert_eq!(
            validate_capacity(max_ring),
            Err(PoolCapacityError {
                requested: max_ring,
            })
        );
    }
}
