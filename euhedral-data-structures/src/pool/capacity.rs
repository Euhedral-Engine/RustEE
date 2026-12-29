// verus: proven
use crate::queues::queue_utils::{MAX_SIZE, round_chunk_size};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{rounded_power_of_two, rounded_slots};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// Largest power-of-two capacity supported by the object pools.
pub const MAX_CAPACITY: usize = (MAX_SIZE / 2) as usize;

/// A requested capacity that cannot fit the bounded return queue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolCapacityError {
    /// The rejected capacity argument passed to `with_capacity`.
    pub requested: usize,
}

#[inline]
pub(super) fn validate_capacity(requested: usize) -> (result: Result<usize, PoolCapacityError>)
    ensures
        result.is_ok() == (1 <= requested <= MAX_CAPACITY),
        match result {
            Ok(capacity) => {
                &&& requested <= capacity <= MAX_CAPACITY
                &&& capacity == rounded_slots(requested as u64)
                &&& capacity == rounded_slots(capacity as u64)
            },
            Err(error) => error.requested == requested,
        },
{
    if requested == 0 || requested > MAX_CAPACITY {
        return Err(PoolCapacityError { requested });
    }
    let rounded = round_chunk_size(requested as u64);
    proof {
        let shift = choose|shift: nat| shift <= 30 && rounded == #[trigger] pow2(shift);
        assert(MAX_CAPACITY == 536870912) by (compute);
        assert(pow2(29) == 536870912) by {
            reveal_with_fuel(vstd::arithmetic::power::pow, 31);
        }
        if shift < 29 {
            lemma_pow2_strictly_increases(shift, 29);
        } else if shift == 30 {
            assert(pow2(30) == MAX_SIZE) by {
                reveal_with_fuel(vstd::arithmetic::power::pow, 31);
            }
            assert(rounded / 2 == MAX_CAPACITY);
            assert(rounded / 2 < requested);
        }
        assert(rounded <= MAX_CAPACITY);
        rounded_power_of_two(rounded, shift);
    }
    Ok(rounded as usize)
}

} // verus!
