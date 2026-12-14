//! A single-slot, latest-wins lock-free hand-off cell.

use std::fmt;
use std::marker::PhantomData;
use std::ptr;
use std::sync::atomic::{AtomicPtr, Ordering};

/// A single-slot, latest-wins hand-off cell holding at most one owned `T`.
///
/// Writers publish by swapping in a freshly boxed value and dropping any superseded value; the
/// consumer swaps the slot back to null and takes sole ownership of the value. Nothing is shared
/// between threads after a hand-off, and dropping the mailbox frees any undrained value.
///
/// Thread safe: `Send` and `Sync` whenever `T: Send`.
pub struct Mailbox<T> {
    ptr: AtomicPtr<T>,
    _marker: PhantomData<*mut T>,
}

// SAFETY: `Mailbox` transfers sole ownership of `T` from writer to reader (or drops it on
// replacement or drop) and never shares `&T` across threads, so `T: Send` suffices for both
// `Send` and `Sync`.
unsafe impl<T: Send> Send for Mailbox<T> {}
// SAFETY: as above; concurrent `replace` and `take` calls each receive exclusive ownership of any
// non-null pointer they swap out of `ptr`.
unsafe impl<T: Send> Sync for Mailbox<T> {}

impl<T> Mailbox<T> {
    /// An empty mailbox.
    pub const fn new() -> Self {
        Self {
            ptr: AtomicPtr::new(ptr::null_mut()),
            _marker: PhantomData,
        }
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `AcqRel` ordering.
    pub fn replace(&self, value: T) {
        self.replace_with(value, Ordering::AcqRel);
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `SeqCst` ordering for
    /// Dekker pairing with a [`ClaimCell`](super::ClaimCell) release.
    pub fn replace_seq_cst(&self, value: T) {
        self.replace_with(value, Ordering::SeqCst);
    }

    fn replace_with(&self, value: T, order: Ordering) {
        let raw = Box::into_raw(Box::new(value));
        let old = self.ptr.swap(raw, order);
        if !old.is_null() {
            // SAFETY: every non-null pointer stored in `self.ptr` came from `Box::into_raw` here,
            // and `swap` transferred sole ownership of `old` to this caller.
            drop(unsafe { Box::from_raw(old) });
        }
    }

    /// Takes the pending value if present. Allocates nothing and avoids an atomic read-modify-write
    /// when the slot is empty.
    pub fn take(&self) -> Option<T> {
        if self.ptr.load(Ordering::Acquire).is_null() {
            return None;
        }
        let raw = self.ptr.swap(ptr::null_mut(), Ordering::AcqRel);
        if raw.is_null() {
            return None;
        }
        // SAFETY: as in `replace_with`, `swap` transferred sole ownership of `raw` to this caller.
        Some(*unsafe { Box::from_raw(raw) })
    }

    /// Whether the slot is empty, observed with `SeqCst` ordering for Dekker re-checks.
    pub fn is_empty_seq_cst(&self) -> bool {
        self.ptr.load(Ordering::SeqCst).is_null()
    }
}

impl<T> Default for Mailbox<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> fmt::Debug for Mailbox<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mailbox")
            .field("empty", &self.ptr.load(Ordering::Relaxed).is_null())
            .finish()
    }
}

impl<T> Drop for Mailbox<T> {
    fn drop(&mut self) {
        let raw = *self.ptr.get_mut();
        if !raw.is_null() {
            // SAFETY: `&mut self` grants exclusive access, and `raw` came from `Box::into_raw`.
            drop(unsafe { Box::from_raw(raw) });
        }
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/sync/mailbox.rs"]
mod tests;
