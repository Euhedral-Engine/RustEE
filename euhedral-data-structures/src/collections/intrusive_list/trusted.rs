// verus: trusted
use super::ListStamp;
#[cfg(not(verus_keep_ghost))]
use core::marker::PhantomData;
use std::sync::Arc;
use vstd::prelude::*;

// Native iterator auto-traits depend only on the borrowed store and selector.
// The link projection exists only in Verus proofs.
#[cfg(verus_keep_ghost)]
pub(super) type StoredProjection<T> = super::LinkProjection<T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type StoredProjection<T> = PhantomData<fn() -> T>;

verus! {

// Both references keep their allocations live. Arc::ptr_eq therefore compares live
// allocation identities. A linked node's Arc holds the same identity even if its head drops.
#[verifier::external_body]
#[inline]
pub(super) fn same_allocation(left: &Arc<ListStamp>, right: &Arc<ListStamp>) -> (same: bool)
    ensures same == (*left == *right),
    no_unwind
{
    Arc::ptr_eq(left, right)
}

} // verus!
