//! Lock-free, fixed-capacity dense `u32` free-index stack with double-push refusal.
//!
//! Thread safe: [`FreeIndexStack`] is `Send + Sync`, and [`pop`](FreeIndexStack::pop) and
//! [`push`](FreeIndexStack::push) may be called concurrently from any thread.

use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use crate::atomics::CachePadded;

use super::{EMPTY_INDEX, pack_tagged, unpack_tagged};

/// Error returned when [`FreeIndexStack::new_full`] or [`FreeIndexStack::new_empty`] receives a
/// capacity above [`FreeIndexStack::MAX_CAPACITY`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeIndexStackCapacityError {
    /// The rejected capacity argument.
    pub requested: u32,
}

impl fmt::Display for FreeIndexStackCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "free-index stack capacity {} exceeds maximum {}",
            self.requested,
            FreeIndexStack::MAX_CAPACITY
        )
    }
}

impl Error for FreeIndexStackCapacityError {}

/// Lock-free, fixed-capacity LIFO stack of dense `u32` indices in `0..capacity`.
///
/// Allocates once at construction and performs zero heap allocations on [`pop`](Self::pop) or
/// [`push`](Self::push). Duplicate pushes of already-free indices and out-of-bounds indices are
/// refused with `false` without corrupting the stack.
///
/// Thread safe (`Send + Sync`).
pub struct FreeIndexStack {
    head: CachePadded<AtomicU64>,
    next: Box<[AtomicU32]>,
    in_use: Box<[AtomicU64]>,
    capacity: u32,
}

impl FreeIndexStack {
    /// Largest capacity accepted by [`new_full`](Self::new_full) and
    /// [`new_empty`](Self::new_empty) (`u32::MAX` is reserved as the empty sentinel).
    pub const MAX_CAPACITY: u32 = EMPTY_INDEX - 1;

    /// Creates a stack containing indices `0..capacity` in ascending order (`0` pops first).
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] when `capacity > Self::MAX_CAPACITY`.
    pub fn new_full(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        if capacity > Self::MAX_CAPACITY {
            return Err(FreeIndexStackCapacityError {
                requested: capacity,
            });
        }
        if capacity == 0 {
            return Ok(Self {
                head: CachePadded::new(AtomicU64::new(pack_tagged(0, EMPTY_INDEX))),
                next: Box::new([]),
                in_use: Box::new([]),
                capacity: 0,
            });
        }
        let len = capacity as usize;
        let mut next = Vec::with_capacity(len);
        for i in 0..capacity - 1 {
            next.push(AtomicU32::new(i + 1));
        }
        next.push(AtomicU32::new(EMPTY_INDEX));
        let words = len.div_ceil(64);
        let in_use = (0..words).map(|_| AtomicU64::new(0)).collect();
        Ok(Self {
            head: CachePadded::new(AtomicU64::new(pack_tagged(0, 0))),
            next: next.into_boxed_slice(),
            in_use,
            capacity,
        })
    }

    /// Creates an empty stack with all indices `0..capacity` marked checked out so callers may
    /// [`push`](Self::push) each index as it becomes free.
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] when `capacity > Self::MAX_CAPACITY`.
    pub fn new_empty(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        if capacity > Self::MAX_CAPACITY {
            return Err(FreeIndexStackCapacityError {
                requested: capacity,
            });
        }
        let len = capacity as usize;
        let next = (0..len).map(|_| AtomicU32::new(EMPTY_INDEX)).collect();
        let words = len.div_ceil(64);
        let mut in_use: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(u64::MAX)).collect();
        let rem = len & 63;
        if rem != 0 {
            *in_use[words - 1].get_mut() = (1u64 << rem) - 1;
        }
        Ok(Self {
            head: CachePadded::new(AtomicU64::new(pack_tagged(0, EMPTY_INDEX))),
            next,
            in_use: in_use.into_boxed_slice(),
            capacity,
        })
    }

    /// Pops one free index in LIFO order, or returns `None` if the stack is empty.
    #[inline]
    pub fn pop(&self) -> Option<u32> {
        let mut cur = self.head.load(Ordering::Acquire);
        loop {
            let (tag, idx) = unpack_tagged(cur);
            if idx == EMPTY_INDEX {
                return None;
            }
            // Reading `next[idx]` atomically avoids data races if another thread pops and
            // re-pushes `idx`; the tagged CAS below rejects stale snapshots.
            let next = self.next[idx as usize].load(Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), next);
            match self.head.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    let word = (idx as usize) >> 6;
                    let mask = 1u64 << (idx & 63);
                    self.in_use[word].fetch_or(mask, Ordering::Release);
                    return Some(idx);
                }
                Err(actual) => cur = actual,
            }
        }
    }

    /// Returns `idx` to the stack.
    ///
    /// Returns `true` if `idx` was checked out and is now available to [`pop`](Self::pop), or
    /// `false` without mutating the stack if `idx >= capacity` or `idx` is already free.
    #[inline]
    pub fn push(&self, idx: u32) -> bool {
        if idx >= self.capacity {
            return false;
        }
        let word = (idx as usize) >> 6;
        let mask = 1u64 << (idx & 63);
        if (self.in_use[word].fetch_and(!mask, Ordering::AcqRel) & mask) == 0 {
            return false;
        }
        let mut cur = self.head.load(Ordering::Acquire);
        loop {
            let (tag, old_head) = unpack_tagged(cur);
            self.next[idx as usize].store(old_head, Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), idx);
            match self.head.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(actual) => cur = actual,
            }
        }
    }

    /// Returns the fixed capacity of the stack.
    #[inline]
    pub fn capacity(&self) -> u32 {
        self.capacity
    }

    /// Returns `true` if no free index is currently available.
    #[inline]
    pub fn is_empty(&self) -> bool {
        unpack_tagged(self.head.load(Ordering::Acquire)).1 == EMPTY_INDEX
    }
}

impl fmt::Debug for FreeIndexStack {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FreeIndexStack")
            .field("capacity", &self.capacity)
            .field("is_empty", &self.is_empty())
            .finish()
    }
}
