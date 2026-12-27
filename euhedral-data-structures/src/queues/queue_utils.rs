// verus: proven
//! Queue sizing, indexing, and ticket helpers (`QueueUtils` upstream).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::queue_utils::{
    advance_ring_slot, max_size_power, ring_slot, rounding_exponent, rounding_value, signed_slot,
};
#[cfg(verus_keep_ghost)]
pub use super::verus::queue_utils::{rounded_power_of_two, rounded_slots};
#[cfg(verus_keep_ghost)]
use vstd::bits::lemma_u128_shr_is_div;

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

#[cfg(verus_keep_ghost)]
use super::core_config::Config;
#[cfg(verus_keep_ghost)]
use super::verus::sp_credit::{
    credit_epoch, exact_ticket_distance, exact_wrapping_credit, represents,
};
#[cfg(verus_keep_ghost)]
use super::verus::ticket_period::{credit_within_window, unsigned_ticket_distance};
#[cfg(verus_keep_ghost)]
use vstd::bits::lemma_u64_shr_is_div;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {

/// Largest ring a queue will allocate.
pub const MAX_SIZE: u64 = 1 << 30;

/// Counters advance by two per element, so the low bit is free for the multi-producer resize flag.
pub(crate) const SHIFT: u32 = 1;
pub(crate) const INCREMENT: i64 = 1 << SHIFT;
/// Set in the tail while one producer is installing a new chunk.
pub(crate) const RESIZING: i64 = INCREMENT >> 1;

/// An unpublished slot.
pub(crate) const EMPTY: u8 = 0;
/// A slot that owns a published value.
pub(crate) const FULL: u8 = 1;
/// A slot that hands the consumer off to the next chunk.
pub(crate) const LINK: u8 = 2;
pub(super) const LINK_ADDRESS: usize = 1;

#[inline(always)]
pub(super) fn compact_slot_state(address: usize) -> (state: u8)
    ensures
        (state == EMPTY) <==> address == 0,
        (state == LINK) <==> address == LINK_ADDRESS,
        (state == FULL) <==> address != 0 && address != LINK_ADDRESS,
        address != 0 && address & 1 == 0 ==> state == FULL,
    opens_invariants none
    no_unwind
{
    if address == 0 {
        EMPTY
    } else if address == LINK_ADDRESS {
        proof {
            assert(address & 1 != 0) by (bit_vector) requires address == 1;
        }
        LINK
    } else {
        FULL
    }
}

/// The high 64 bits of the unsigned 128-bit product, used to map a random seed onto `0..n`.
#[inline]
pub fn unsigned_multiply_high(a: u64, b: u64) -> (high: u64)
    ensures
        high as int == (a as int * b as int) / 0x1_0000_0000_0000_0000,
        b > 0 ==> high < b,
{
    proof {
        assert((a as int * b as int) <= u128::MAX) by (nonlinear_arith)
            requires 0 <= a <= u64::MAX, 0 <= b <= u64::MAX;
    }
    let product = (a as u128) * (b as u128);
    let high = product >> 64;
    proof {
        lemma_u128_shr_is_div(product, 64);
        assert(pow2(64) == 0x1_0000_0000_0000_0000) by {
            vstd::arithmetic::power2::lemma_pow2_adds(32, 32);
            reveal_with_fuel(vstd::arithmetic::power::pow, 33);
        }
        assert(high <= u64::MAX as u128) by (bit_vector)
            requires high == product >> 64;
        if b > 0 {
            assert((a as int * b as int) < 0x1_0000_0000_0000_0000 * b as int)
                by (nonlinear_arith) requires 0 <= a <= u64::MAX, b > 0;
        }
    }
    high as u64
}

/// Rounds a chunk size up to a power of two, capped at [`MAX_SIZE`].
///
/// # Panics
///
/// Panics if `chunk_size` is zero.
#[inline]
pub fn round_chunk_size(chunk_size: u64) -> (rounded: u64)
    requires chunk_size > 0,
    ensures
        rounded == rounded_slots(chunk_size),
        1 <= rounded <= MAX_SIZE,
        chunk_size >= 2 ==> rounded >= 2,
        exists|shift: nat| shift <= 30 && rounded == #[trigger] pow2(shift),
        chunk_size >= MAX_SIZE ==> rounded == MAX_SIZE,
        chunk_size < MAX_SIZE ==> chunk_size <= rounded && (rounded == 1 || rounded / 2 < chunk_size),
{
    assert!(chunk_size > 0, "chunk size must be positive");
    if chunk_size >= MAX_SIZE {
        proof {
            max_size_power();
            assert(MAX_SIZE >= 2) by (compute);
        }
        return MAX_SIZE;
    }
    let below = chunk_size - 1;
    let width = 64 - below.leading_zeros();
    proof {
        rounding_exponent(below, width);
    }
    let rounded = 1u64 << width;
    proof {
        rounding_value(below, width, rounded);
        assert(width == 64 - vstd::std_specs::bits::u64_leading_zeros(below));
    }
    rounded
}

/// Returns an epoch with positive credit from a head sample in the active window.
#[inline]
pub(super) fn sp_credit_epoch(head: i64, tail: i64, window: i64) -> (epoch: Option<i64>)
    requires 0 <= window,
    ensures
        epoch == credit_epoch(head, tail, window),
        epoch.is_some() ==> epoch.unwrap() != tail,
    opens_invariants none
    no_unwind
{
    let used = tail.wrapping_sub(head) as u64;
    proof {
        credit_within_window(head, tail, window);
    }
    if used < window as u64 {
        Some(head.wrapping_add(window))
    } else {
        None
    }
}

/// The length used to allocate a ring and the counter mask that indexes it.
pub(crate) struct RingLayout {
    len: usize,
    mask: u64,
}

impl RingLayout {
    pub(crate) closed spec fn slots(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub(in crate::queues) fn slots_are_power_of_two(&self)
        ensures exists |shift: nat| shift <= 30 && self.slots() == #[trigger] pow2(shift),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
    }

    pub(crate) closed spec fn counter_mask(&self) -> u64 {
        self.mask
    }

    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        &&& self.mask as int == 2 * (self.len as int - 1)
        &&& exists|shift: nat| shift <= 30 && self.len == #[trigger] pow2(shift)
    }

    #[inline]
    pub(crate) fn new(chunk_size: u64) -> (ring: Self)
        requires chunk_size > 0,
        ensures
            ring.slots() == rounded_slots(chunk_size),
            1 <= ring.slots() <= MAX_SIZE,
            chunk_size >= 2 ==> ring.slots() >= 2,
            ring.counter_mask() as int == 2 * (ring.slots() as int - 1),
            exists|shift: nat| shift <= 30 && ring.slots() == #[trigger] pow2(shift),
            chunk_size >= MAX_SIZE ==> ring.slots() == MAX_SIZE,
            chunk_size < MAX_SIZE ==> chunk_size <= ring.slots()
                && (ring.slots() == 1 || ring.slots() / 2 < chunk_size),
    {
        let slots = round_chunk_size(chunk_size);
        let mask = (slots - 1) << SHIFT;
        proof {
            let last = (slots - 1) as u64;
            max_size_power();
            assert(mask == 2 * last) by (bit_vector)
                requires mask == last << SHIFT, last < MAX_SIZE;
            assert(slots <= usize::MAX);
        }
        Self { len: slots as usize, mask }
    }

    #[inline]
    pub(crate) fn len(&self) -> (slots: usize)
        ensures slots == self.slots(),
    {
        self.len
    }

    #[inline]
    pub(crate) fn mask(&self) -> (mask: u64)
        ensures mask == self.counter_mask(),
    {
        self.mask
    }

    #[inline(always)]
    #[allow(dead_code, reason = "the exponent is erased from the native slot lookup")]
    pub(in crate::queues) fn slot_exponent(&self) -> (out: Ghost<nat>)
        ensures out@ <= 30, self.slots() == pow2(out@),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        Ghost(choose|shift: nat| shift <= 30 && self.slots() == #[trigger] pow2(shift))
    }

    #[inline]
    pub(crate) fn index(&self, position: i64) -> (index: usize)
        ensures
            index < self.slots(),
            index <= isize::MAX as usize,
            index as int == (position as int / 2) % self.slots() as int,
        opens_invariants none
        no_unwind
    {
        let bits = position as u64;
        proof { use_type_invariant(self); }
        let index = ring_index(bits, self.mask);
        proof {
            let shift = choose|shift: nat| shift <= 30 && self.len == #[trigger] pow2(shift);
            signed_slot(position, bits, shift);
            max_size_power();
            if shift < 30 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(shift, 30);
            }
            assert(index <= isize::MAX as usize);
        }
        index
    }

    #[inline(always)]
    pub(in crate::queues) fn advance_index(
        &self,
        idx: usize,
        count: u64,
        Ghost(ticket): Ghost<int>,
    ) -> (next: usize)
        requires
            0 <= ticket,
            idx as int == ticket % self.slots() as int,
        ensures
            next < self.slots(),
            next <= isize::MAX as usize,
            next as int == (ticket + count as int) % self.slots() as int,
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(self); }
        let next = ((idx as u64).wrapping_add(count) & (self.mask >> SHIFT)) as usize;
        proof {
            let shift = choose|shift: nat| shift <= 30 && self.len == #[trigger] pow2(shift);
            advance_ring_slot(idx, count, self.mask, shift, ticket);
        }
        next
    }
}

/// The mask that wraps a counter onto a ring of `round_chunk_size(chunk_size)` slots, in counter units.
#[inline]
pub fn chunk_mask(chunk_size: u64) -> (mask: u64)
    requires chunk_size > 0,
    ensures
        exists|shift: nat| shift <= 30
            && mask as int == 2 * (#[trigger] pow2(shift) - 1)
            && (if chunk_size >= MAX_SIZE {
                pow2(shift) == MAX_SIZE
            } else {
                chunk_size <= pow2(shift) && (pow2(shift) == 1 || pow2(shift) / 2 < chunk_size)
            }),
{
    RingLayout::new(chunk_size).mask()
}

#[inline]
fn ring_index(position: u64, mask: u64) -> (slot: usize)
    requires
        exists|shift: nat| shift <= 30 && mask as int == 2 * (#[trigger] pow2(shift) - 1),
    ensures
        forall|shift: nat| shift <= 30 && mask as int == 2 * (#[trigger] pow2(shift) - 1)
            ==> slot < pow2(shift) && slot as nat == (position as nat / 2) % pow2(shift),
    opens_invariants none
    no_unwind
{
    let wrapped = (position & mask) >> SHIFT;
    proof {
        assert forall|shift: nat| shift <= 30 && mask as int == 2 * (#[trigger] pow2(shift) - 1)
            implies wrapped < pow2(shift) && wrapped as nat == (position as nat / 2) % pow2(shift) by {
            ring_slot(position, mask, shift);
        }
        let shift = choose|shift: nat| shift <= 30 && mask as int == 2 * (#[trigger] pow2(shift) - 1);
        assert(wrapped < 1073741824) by {
            max_size_power();
            if shift < 30 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(shift, 30);
            }
        }
        assert(wrapped <= usize::MAX);
    }
    let slot = wrapped as usize;
    proof {
        assert(slot as u64 == wrapped);
    }
    slot
}

} // verus!

#[inline(always)]
#[verus_spec(exhausted =>
    with Ghost(positions): Ghost<(int, int)>
    requires
        represents(tail, positions.0),
        represents(epoch, positions.1),
        0 <= positions.1 - positions.0 <= i64::MAX,
    ensures exhausted <==> positions.0 == positions.1,
    opens_invariants none
    no_unwind
)]
pub(super) fn sp_credit_exhausted(epoch: i64, tail: i64) -> bool {
    proof! { exact_ticket_distance(tail, epoch, positions.0, positions.1); }
    epoch == tail
}

#[inline(always)]
#[verus_spec(room =>
    with Ghost(config): Ghost<Config>, Ghost(positions): Ghost<(int, int)>
    requires
        config.valid_credit_window(),
        represents(tail, positions.0),
        represents(epoch, positions.1),
        0 <= positions.1 - positions.0 <= config.credit_window(),
    ensures
        room == wrapping_sub(epoch, tail),
        room as int == positions.1 - positions.0,
    opens_invariants none
    no_unwind
)]
pub(super) fn sp_room(epoch: i64, tail: i64) -> i64 {
    proof! { exact_ticket_distance(tail, epoch, positions.0, positions.1); }
    epoch.wrapping_sub(tail)
}

#[inline(always)]
#[verus_spec(room =>
    ensures room == wrapping_sub(limit, tail),
    opens_invariants none
    no_unwind
)]
pub(super) fn mp_room(limit: i64, tail: i64) -> i64 {
    limit.wrapping_sub(tail)
}

#[inline(always)]
#[verus_spec(used =>
    ensures used == unsigned_ticket_distance(tail, head),
    opens_invariants none
    no_unwind
)]
pub(super) fn mp_used(tail: i64, head: i64) -> u64 {
    tail.wrapping_sub(head) as u64
}

#[inline(always)]
#[verus_spec(count =>
    ensures count == if wanted < room { wanted } else { room },
    opens_invariants none
    no_unwind
)]
pub(super) fn mp_min_count(wanted: i64, room: i64) -> i64 {
    if wanted < room { wanted } else { room }
}

#[inline(always)]
#[verus_spec(wanted =>
    ensures
        wanted % 2 == 0,
        0 <= wanted <= 2 * remaining as int,
        remaining > 0 ==> wanted >= INCREMENT,
        2 * remaining as int <= i64::MAX ==> wanted == 2 * remaining as int,
    opens_invariants none
    no_unwind
)]
pub(super) fn mp_fill_wanted(remaining: usize) -> i64 {
    proof! { assert(INCREMENT == 2) by (compute); }
    let limit = (i64::MAX / INCREMENT) as u64;
    let requested = remaining as u64;
    let slots = if requested < limit { requested } else { limit };
    proof! {
        assert(requested as int == remaining as int);
        assert(0 < limit <= i64::MAX as u64 / 2);
        assert(slots as int <= i64::MAX as int / 2);
    }
    let wanted = (slots as i64) << SHIFT;
    proof! {
        assert(wanted == 2 * (slots as i64)) by (bit_vector)
            requires slots as i64 <= i64::MAX / 2, 0 <= slots as i64,
                     wanted == (slots as i64) << SHIFT;
    }
    wanted
}

#[inline(always)]
#[verus_spec(slots =>
    with Ghost(remaining): Ghost<usize>
    requires 0 <= count <= 2 * remaining as int,
    ensures slots as int == count as int / 2, slots <= remaining,
    opens_invariants none
    no_unwind
)]
pub(super) fn mp_fill_count(count: i64) -> usize {
    let slots = count >> SHIFT;
    proof! {
        assert((slots as u64) == (count as u64) >> 1u64) by (bit_vector)
            requires 0 <= count, slots == count >> 1;
        lemma_u64_shr_is_div(count as u64, 1);
        assert(pow2(1) == 2) by (compute);
        assert(0 <= slots) by (bit_vector) requires 0 <= count, slots == count >> 1;
        assert(slots as int == count as int / 2);
    }
    slots as usize
}

#[inline(always)]
#[verus_spec(count =>
    with Ghost(config): Ghost<Config>
    requires config.valid_credit_window(), 0 <= room <= config.credit_window(), room % 2 == 0,
    ensures
        count as int == if room as int / 2 <= requested { room as int / 2 } else { requested as int },
        count <= requested,
        2 * count as int <= room,
        (count > 0) <==> room > 0 && requested > 0,
    opens_invariants none
    no_unwind
)]
pub(super) fn sp_batch_count(room: i64, requested: usize) -> usize {
    let slots = room >> SHIFT;
    proof! {
        assert((slots as u64) == (room as u64) >> 1u64) by (bit_vector)
            requires 0 <= room, slots == room >> 1;
        lemma_u64_shr_is_div(room as u64, 1);
        assert(pow2(1) == 2) by (compute);
        assert(0 <= slots) by (bit_vector) requires 0 <= room, slots == room >> 1;
        assert(slots as int == room as int / 2);
        assert(MAX_SIZE <= usize::MAX) by (compute);
    }
    let slots = slots as usize;
    if slots < requested { slots } else { requested }
}

/// Advances the current slot by one position in the same ticket space.
#[inline(always)]
#[verus_spec(next =>
    with Ghost(position): Ghost<int>
    requires represents(ticket, position),
    ensures next == wrapping_add(ticket, INCREMENT), represents(next, position + INCREMENT),
    opens_invariants none
    no_unwind
)]
pub(super) fn sp_next_ticket(ticket: i64) -> i64 {
    proof! {
        assert(INCREMENT == 2) by (compute);
        exact_wrapping_credit(ticket, ticket, INCREMENT, position, position);
    }
    ticket.wrapping_add(INCREMENT)
}
