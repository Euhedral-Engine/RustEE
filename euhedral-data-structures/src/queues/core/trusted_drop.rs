// verus: trusted
//! Minimal trusted unwind guards for verified bounded queue operations.

use super::QueueWord;
use crate::queues::consumer_claim::ConsumerLock;
use vstd::prelude::*;

verus! {

/// Publishes the consumer's head if a drain unwinds before calling its verified commit path.
pub(in crate::queues) struct BoundedHeadCommit<'a> {
    pub(in crate::queues) cell: &'a QueueWord,
    pub(in crate::queues) head: i64,
}

#[verifier::external_body]
#[inline(always)]
pub(in crate::queues) fn forget_consumer_lock(lock: ConsumerLock<'_>)
    requires !lock.active(),
    opens_invariants none
    no_unwind
{
    std::mem::forget(lock);
}

#[verifier::external_body]
#[inline(always)]
pub(in crate::queues) fn forget_bounded_head_commit(commit: BoundedHeadCommit<'_>)
    opens_invariants none
    no_unwind
{
    std::mem::forget(commit);
}

} // verus!

// Verus only checks empty-mask Drop impls. Unwinding a consumer callback or item destructor
// can leave the head unpublished unless this unwind guard runs. Normal exits publish via the
// verified bounded protocol and consume the guard with `forget_bounded_head_commit`.
impl Drop for BoundedHeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}
