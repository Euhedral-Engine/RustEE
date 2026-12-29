// verus: trusted
//! Unwind drop guard, default-capacity panic boundary, and erased proof aliases for
//! `SizeClassPool`.

#[cfg(verus_keep_ghost)]
use super::SizeClassPool;
use super::SizeClassPoolCapacityError;
use super::dispatch::DrainGuard;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) use super::proof::{SizeClassPoolAccess, ValueVault};
#[cfg(not(verus_keep_ghost))]
pub(super) type SizeClassPoolAccess = ();
#[cfg(not(verus_keep_ghost))]
pub(super) type ValueVault = ();

impl<const CLASSES: usize> Drop for DrainGuard<'_, CLASSES> {
    fn drop(&mut self) {
        let mut next = self.next;
        self.pool.unwind_walk(&mut next);
    }
}

verus! {

#[cold]
#[verifier::external_body]
pub(super) fn panic_default_pool(error: SizeClassPoolCapacityError) -> !
    requires error.requested == SizeClassPool::<0>::DEFAULT_MAX_ENTRIES,
{
    panic!("cannot construct the default size-class pool: {error}")
}

} // verus!
