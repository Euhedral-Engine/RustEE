// verus: proven
//! A per-thread SplitMix64 stream.

use state::advance;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub use state::RandomStep;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::u64_specs::wrapping_mul;

mod state;

verus! {

pub open spec fn mix(state: u64) -> u64 {
    let first = wrapping_mul(state ^ (state >> 30), 0xbf58_476d_1ce4_e5b9);
    let second = wrapping_mul(first ^ (first >> 27), 0x94d0_49bb_1331_11eb);
    second ^ (second >> 31)
}

pub open spec fn signed(raw: u64) -> i64 {
    if raw <= i64::MAX as u64 {
        raw as i64
    } else {
        ((raw as int) - 0x1_0000_0000_0000_0000) as i64
    }
}

#[inline]
pub(crate) fn signed_word(raw: u64) -> (result: i64)
    ensures result == signed(raw),
    opens_invariants none
    no_unwind
{
    if raw <= i64::MAX as u64 {
        return raw as i64;
    }
    ((raw as i128) - 0x1_0000_0000_0000_0000i128) as i64
}

} // verus!

/// Advances this thread's SplitMix64 stream. The first call seeds the thread's state.
#[verus_spec(raw =>
    with -> receipt: Ghost<RandomStep>
    ensures
        receipt@.after == receipt@.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        raw == mix(receipt@.after),
    opens_invariants none
)]
#[inline]
pub fn next_u64() -> u64 {
    let (state, _receipt) = advance();
    let first = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let second = (first ^ (first >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    proof_with! { |= _receipt }
    second ^ (second >> 31)
}
