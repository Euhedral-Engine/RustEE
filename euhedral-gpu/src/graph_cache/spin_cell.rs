//! Short-hold `AtomicBool` CAS guard around in-memory cache state.
//!
//! Never held across device calls, caller predicates, or graph drops.

use std::cell::UnsafeCell;
use std::hint::spin_loop;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, Ordering};

/// Short-hold CAS guard around in-memory state.
pub(super) struct SpinCell<T> {
    held: AtomicBool,
    value: UnsafeCell<T>,
}

// SAFETY: `SpinCell` enforces exclusive access via `held` with Acquire/Release ordering;
// `T: Send` is required because `T` is mutated from multiple threads.
unsafe impl<T: Send> Sync for SpinCell<T> {}

pub(super) struct SpinGuard<'a, T> {
    cell: &'a SpinCell<T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> SpinCell<T> {
    pub(super) fn new(value: T) -> Self {
        Self {
            held: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    #[inline]
    pub(super) fn acquire(&self) -> SpinGuard<'_, T> {
        while self
            .held
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            while self.held.load(Ordering::Relaxed) {
                #[allow(
                    clippy::disallowed_methods,
                    reason = "JAVA-BACKOFF: short CAS guard around in-memory cache map and LRU operations"
                )]
                spin_loop();
            }
        }
        SpinGuard {
            cell: self,
            _not_send: PhantomData,
        }
    }
}

impl<T> Deref for SpinGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: `SpinGuard` holds `cell.held == true`, granting exclusive access to `cell.value`.
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> DerefMut for SpinGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: `SpinGuard` holds `cell.held == true`, granting exclusive access to `cell.value`.
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.cell.held.store(false, Ordering::Release);
    }
}
