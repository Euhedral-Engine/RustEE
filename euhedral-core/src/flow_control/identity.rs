//! Checked allocation of identities that may outlive the object that issued them.

use std::sync::atomic::{AtomicU64, Ordering};

pub(super) struct IdentityAllocator(AtomicU64);

impl IdentityAllocator {
    pub(super) const fn new() -> Self {
        Self(AtomicU64::new(1))
    }

    pub(super) fn allocate(&self) -> u64 {
        self.0
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, successor)
            .expect("flow control identities exhausted")
    }
}

pub(super) fn successor(current: u64) -> Option<u64> {
    current.checked_add(1)
}
