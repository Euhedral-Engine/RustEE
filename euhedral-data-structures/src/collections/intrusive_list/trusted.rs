// verus: trusted
use super::ListStamp;
use std::sync::Arc;
use vstd::prelude::*;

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
