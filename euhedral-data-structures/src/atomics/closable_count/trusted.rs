// verus: trusted
//! What the closable count's proof takes on trust: the build switch between the Verus-only machine and its plain
//! stand-ins, two bodies Verus does not check, the axiom on how many entries are in at once, and the `Drop` of
//! `Leaving`. Everything here is reviewed by hand (see PROOFS.md).

use super::super::padding::CachePadded;
#[cfg(verus_keep_ghost)]
pub(super) use super::super::verus::closable_count::*;
#[cfg(verus_keep_ghost)]
pub(super) use super::super::verus::padding::*;
use super::Leaving;
#[cfg(not(verus_keep_ghost))]
mod erased;
#[cfg(not(verus_keep_ghost))]
pub(super) use erased::*;
#[cfg(verus_keep_ghost)]
pub(super) use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

/// Borrows the value a `CachePadded` wraps.
#[verifier::external_body]
pub(super) fn padded_get<T>(padded: &CachePadded<T>) -> (inner: &T)
    ensures
        *inner == padded_inner(*padded),
    opens_invariants none
    no_unwind
{
    &padded.0
}

/// Axiom: fewer than 2^63 entries are in the count at once. A time bound, not provable: with `keep` an entry holds
/// no memory, and 2^63 enters take centuries.
pub(super) axiom fn axiom_fewer_than_max_entries(tracked count: &CountMachine::count)
    ensures
        count.value() < MAX_COUNT;

/// Debug check that `entries` were in the count (whose value was `before`) when they left.
#[verifier::external_body]
#[inline]
pub(super) fn check_left(before: i64, entries: u64)
    requires
        (before & i64::MAX) as u64 >= entries,
    opens_invariants none
    no_unwind
{
    debug_assert!(
        (before & i64::MAX) as u64 >= entries,
        "left more entries than entered"
    );
}

} // verus!

impl Drop for Leaving<'_> {
    // Verus checks only a `Drop` that opens no invariant, and leaving opens the count's. Assumption: the compiler runs
    // this exactly once, also when the holder unwinds.
    fn drop(&mut self) {
        self.leave_now();
    }
}
