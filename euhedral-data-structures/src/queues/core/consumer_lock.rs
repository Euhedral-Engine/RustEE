// verus: proven
//! Verified release exit for unwind-safe multi-consumer lock guards.

use super::trusted_drop::forget_consumer_lock;
use crate::queues::consumer_claim::{ConsumerLock, FlagReleased};
use vstd::prelude::*;

verus! {

/// Releases an active consumer lock on the normal path and suppresses its unwind destructor.
#[inline(always)]
pub(in crate::queues) fn finish_consumer_lock(mut lock: ConsumerLock<'_>) -> (released: Tracked<FlagReleased>)
    requires lock.active(),
    ensures
        released@.flag() == lock.id(),
        released@.cell() == lock.flag_cell(),
    opens_invariants [lock.namespace()]
    no_unwind
{
    let released = lock.release();
    forget_consumer_lock(lock);
    released
}

} // verus!
