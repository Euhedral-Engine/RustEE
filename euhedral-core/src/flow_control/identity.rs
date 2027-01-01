// verus: proven
//! Checked allocation of identities that may outlive the object that issued them.

#[cfg(not(verus_keep_ghost))]
use std::sync::atomic::{AtomicU64, Ordering};
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(super) struct IdentityAllocator(AtomicU64);

#[cfg(not(verus_keep_ghost))]
impl IdentityAllocator {
    pub(super) const fn new() -> Self {
        Self(AtomicU64::new(1))
    }

    pub(super) fn allocate(&self) -> u64 {
        self.0
            .try_update(Ordering::Relaxed, Ordering::Relaxed, successor)
            .expect("flow control identities exhausted")
    }
}

#[verus_verify]
#[verus_spec(next =>
    ensures
        next.is_none() <==> current == u64::MAX,
        next.is_some() ==> next.unwrap() as int == current as int + 1,
)]
pub(super) fn successor(current: u64) -> Option<u64> {
    current.checked_add(1)
}
