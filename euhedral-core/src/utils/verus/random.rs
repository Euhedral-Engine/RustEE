// verus: proven

use vstd::prelude::*;

verus! {

pub open spec fn mix(next: u64) -> u64 {
    let first = (next ^ (next >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let second = (first ^ (first >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    second ^ (second >> 31)
}

} // verus!
