//! A shared `Arc` that any thread reads without a lock and one cold path replaces.

#![allow(
    unsafe_code,
    reason = "`ArcCell` turns a pointer into a reference count it keeps alive"
)]

use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, Ordering};

use super::lifecycle::LifecycleMutex;

/// The current `Arc<T>` of a value that changes rarely and is read often: [`load`](Self::load) is an atomic load and a
/// reference-count increment, with no lock and no wait; [`store`](Self::store) takes a lifecycle lock and belongs on a
/// cold path.
///
/// Every distinct `Arc` ever stored stays alive until the cell drops, so a reader that races a store never meets freed
/// memory; storing an `Arc` the cell already holds adds nothing. Thread safe.
pub struct ArcCell<T> {
    current: AtomicPtr<T>,
    held: LifecycleMutex<Vec<Arc<T>>>,
}

impl<T> ArcCell<T> {
    /// A cell holding nothing.
    pub const fn empty() -> Self {
        Self {
            current: AtomicPtr::new(ptr::null_mut()),
            held: LifecycleMutex::new(Vec::new()),
        }
    }

    /// The current value, or `None` while nothing was stored.
    #[inline]
    pub fn load(&self) -> Option<Arc<T>> {
        let raw = self.current.load(Ordering::Acquire).cast_const();
        if raw.is_null() {
            return None;
        }
        // SAFETY: `raw` is `Arc::as_ptr` of an `Arc` in `held`, which keeps it alive until the cell drops, and
        // `&self` borrows the cell; the increment gives the returned `Arc` its own count.
        Some(unsafe {
            Arc::increment_strong_count(raw);
            Arc::from_raw(raw)
        })
    }

    /// Makes `value` the current value. Readers that already loaded keep the one they have.
    pub fn store(&self, value: Arc<T>) {
        let raw = Arc::as_ptr(&value).cast_mut();
        let mut held = self.held.lock();
        if !held.iter().any(|kept| Arc::ptr_eq(kept, &value)) {
            held.push(value);
        }
        self.current.store(raw, Ordering::Release);
    }
}

impl<T> Default for ArcCell<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> std::fmt::Debug for ArcCell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ArcCell").finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/arc_cell.rs"]
mod tests;
