use std::sync::atomic::{AtomicUsize, Ordering};

use super::{Overlapped, SockAddr};

impl Overlapped {
    /// The kernel's writes of a completed call (for the simulated `Sys`).
    ///
    /// # Safety
    /// As [`load_internal`](Self::load_internal), and no other thread reads it at once.
    pub(crate) unsafe fn store_result(ov: *mut Self, status: usize, bytes: usize) {
        // SAFETY: by this function's contract.
        unsafe {
            AtomicUsize::from_ptr(&raw mut (*ov).internal_high).store(bytes, Ordering::Release);
            AtomicUsize::from_ptr(&raw mut (*ov).internal).store(status, Ordering::Release);
        }
    }
}

impl SockAddr {
    pub(crate) fn family(&self) -> u16 {
        u16::from_ne_bytes([self.bytes[0], self.bytes[1]])
    }
}
