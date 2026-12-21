//! Runtime stack operations whose LIFO composition is pending.

use std::error::Error;
use std::fmt;
use std::sync::atomic::AtomicU64;

use super::super::banked_lifo::BankedLifo;
use super::{FreeIndexStack, FreeIndexStackCapacityError, Word};

const _: () = assert!(size_of::<Word>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<Word>() == align_of::<AtomicU64>());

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

impl FreeIndexStack {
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
