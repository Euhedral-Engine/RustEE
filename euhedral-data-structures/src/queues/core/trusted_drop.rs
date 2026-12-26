// verus: trusted
//! Minimal trusted unwind guards for verified queue operations.

use super::QueueWord;
use crate::queues::consumer_claim::ConsumerLock;
use vstd::prelude::*;

/// Publishes the consumer's head when a single-consumer drain finishes or unwinds.
#[verus_verify]
pub(super) struct HeadCommit<'a> {
    pub(super) cell: &'a QueueWord,
    pub(super) head: i64,
}

verus! {

/// Publishes the consumer's head if a bounded drain unwinds before calling its verified commit path.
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

/// Suppresses the unwind-only [`HeadCommit`] destructor once the verified normal-return
/// [`QueueWord::sc_commit_spsc_head`] store has already published `head`.
#[verifier::external_body]
#[inline(always)]
pub(super) fn forget_head_commit(commit: HeadCommit<'_>)
    opens_invariants none
    no_unwind
{
    core::mem::forget(commit);
}

} // verus!

// Verus only checks empty-mask Drop impls. Unwinding a consumer callback or item destructor
// can leave the head unpublished unless this unwind guard runs. Normal exits publish via the
// verified protocol and consume the guard with `forget_bounded_head_commit` or `forget_head_commit`.
impl Drop for BoundedHeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}

impl Drop for HeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}
