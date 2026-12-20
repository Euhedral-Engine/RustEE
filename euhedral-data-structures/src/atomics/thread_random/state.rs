// verus: trusted
//! Thread-local initialization and the read-advance step use standard-library TLS.

use std::cell::Cell;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};
use vstd::prelude::*;

thread_local! {
    static STATE: Cell<u64> = Cell::new(seed());
}

fn seed() -> u64 {
    RandomState::new().build_hasher().finish()
}

verus! {

#[allow(dead_code, reason = "receipt fields are read only by proofs")]
pub ghost struct RandomStep {
    pub before: u64,
    pub after: u64,
}

/// Reads this thread's current state, then advances it once.
#[verifier::external_body]
#[inline]
pub(super) fn advance() -> ((state, receipt): (u64, Ghost<RandomStep>))
    ensures
        receipt@.after == state,
        receipt@.after == receipt@.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
    opens_invariants none
{
    let next = STATE.with(|state| {
        let next = state.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        state.set(next);
        next
    });
    (next, Ghost::assume_new())
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/atomics/thread_random.rs"]
mod tests;
