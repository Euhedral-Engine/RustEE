//! Loom instrumentation for the chunk reuse counters and cells.

use crate::sync::loom as shim;
use core::ops::Deref;
use core::ptr;
use core::sync::atomic::Ordering;

pub(in crate::queues::chunk) struct Cursor(shim::AtomicUsize);

impl Cursor {
    pub(in crate::queues::chunk) fn new(value: usize) -> Self {
        Self(shim::AtomicUsize::new(value))
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the native proof uses the chunk type"
    )]
    pub(in crate::queues::chunk) fn sample<T>(&self, order: Ordering) -> usize {
        self.0.load(order)
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the native proof uses the chunk type"
    )]
    pub(in crate::queues::chunk) fn observe<T>(&self) -> usize {
        self.0.load(Ordering::Acquire)
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the native proof uses the chunk type"
    )]
    pub(in crate::queues::chunk) fn publish<T>(&self, next: usize) {
        self.0.store(next, Ordering::Release);
    }
}

impl Deref for Cursor {
    type Target = shim::AtomicUsize;

    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub(in crate::queues::chunk) struct Cell<T>(shim::AtomicPtr<T>);

impl<T> Cell<T> {
    pub(in crate::queues::chunk) fn new() -> Self {
        Self(shim::AtomicPtr::new(ptr::null_mut()))
    }

    pub(in crate::queues::chunk) fn stage(&self, raw: *mut T) {
        self.0.store(raw, Ordering::Relaxed);
    }

    pub(in crate::queues::chunk) fn read(&self) -> *mut T {
        self.0.load(Ordering::Relaxed)
    }

    #[inline(always)]
    pub(in crate::queues::chunk) fn read_detached(&self) -> *mut T {
        self.read()
    }

    pub(in crate::queues::chunk) unsafe fn recover(raw: *mut T) -> Box<T> {
        // SAFETY: the caller transfers the original pointer with exclusive custody.
        unsafe { Box::from_raw(raw) }
    }
}
