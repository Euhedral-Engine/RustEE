// verus: trusted
//! Trusted unwind-only drop boundary for batched single-consumer head commits.

use crate::queues::sp_access::QueueWord;
use vstd::prelude::*;

/// Publishes the consumer's head when a drain finishes or unwinds.
#[verus_verify]
pub(super) struct HeadCommit<'a> {
    pub(super) cell: &'a QueueWord,
    pub(super) head: i64,
}

impl Drop for HeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}

verus! {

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
