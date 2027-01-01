// verus: proven

use super::local_cell;
#[cfg(verus_keep_ghost)]
use super::local_cell::CellPermission;
#[cfg(verus_keep_ghost)]
use super::random_stream::mix;
use std::cell::Cell;
use vstd::prelude::*;

#[verus_verify]
#[inline]
#[verus_spec(value =>
    with Tracked(permission): Tracked<&mut CellPermission<u64>>
    requires old(permission).matches_cell(state),
    ensures
        final(permission).matches_cell(state),
        final(permission).value() == old(permission).value().wrapping_add(0x9e37_79b9_7f4a_7c15),
        value == mix(final(permission).value()),
)]
pub(super) fn draw(state: &Cell<u64>) -> u64 {
    proof_with! { Tracked(&*permission) }
    let previous = local_cell::read(state);
    let next = previous.wrapping_add(0x9e37_79b9_7f4a_7c15);
    proof_with! { Tracked(permission) }
    local_cell::write(state, next);
    let mut z = next;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
