//! Loom instrumentation for the chunk reuse counters and cells.

use crate::sync::loom as shim;
use core::ptr;
use core::sync::atomic::Ordering;

pub(super) type Cursor = shim::AtomicUsize;

pub(super) struct Cell<T>(shim::AtomicPtr<T>);

impl<T> Cell<T> {
    pub(super) fn new() -> Self {
        Self(shim::AtomicPtr::new(ptr::null_mut()))
    }

    pub(super) fn stage(&self, raw: *mut T) {
        self.0.store(raw, Ordering::Relaxed);
    }

    pub(super) fn read(&self) -> *mut T {
        self.0.load(Ordering::Relaxed)
    }

    pub(super) unsafe fn recover(raw: *mut T) -> Box<T> {
        // SAFETY: the caller transfers the original pointer with exclusive custody.
        unsafe { Box::from_raw(raw) }
    }
}
