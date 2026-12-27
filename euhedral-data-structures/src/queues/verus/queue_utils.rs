// verus: proven
use super::super::queue_utils::MAX_SIZE;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::arithmetic::div_mod::lemma_small_div_converse;
use vstd::arithmetic::power::pow;
use vstd::arithmetic::power2::lemma_pow2_adds;
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
use vstd::arithmetic::power2::pow2;
use vstd::bits::lemma_u64_low_bits_mask_is_mod;
use vstd::bits::lemma_u64_pow2_no_overflow;
use vstd::bits::lemma_u64_shl_is_mul;
use vstd::bits::lemma_u64_shr_is_div;
use vstd::bits::low_bits_mask;
use vstd::prelude::*;
use vstd::std_specs::bits::axiom_u64_leading_zeros;
use vstd::std_specs::bits::u64_leading_zeros;

verus! {

pub open spec fn rounded_slots(requested: u64) -> nat {
    if requested >= MAX_SIZE {
        MAX_SIZE as nat
    } else {
        pow2((64 - u64_leading_zeros(((requested as int - 1) as u64))) as nat)
    }
}

/// Exact rounding of a representable power of two.
pub proof fn rounded_power_of_two(requested: u64, shift: nat)
    requires shift <= 30, requested == pow2(shift),
    ensures rounded_slots(requested) == requested,
{
    max_size_power();
    lemma_pow2_pos(shift);
    if shift < 30 {
        lemma_pow2_strictly_increases(shift, 30);
        let below = (requested as int - 1) as u64;
        axiom_u64_leading_zeros(below);
        let width = (64 - u64_leading_zeros(below)) as u32;
        rounding_exponent(below, width);
        if (width as nat) < shift {
            lemma_pow2_strictly_increases(width as nat, shift);
            assert(pow2(width as nat) <= below);
        } else if (width as nat) > shift {
            if shift < (width - 1) as nat {
                lemma_pow2_strictly_increases(shift, (width - 1) as nat);
            }
            assert(pow2(shift) <= below);
        }
        assert(width == shift);
    }
}

pub(in crate::queues) proof fn max_size_power()
    ensures pow2(30) == MAX_SIZE, MAX_SIZE == 1073741824,
{
    assert(MAX_SIZE == 1073741824) by (compute);
    reveal_with_fuel(pow, 31);
}

/// Every rounded slot count for `requested >= 2` is a power of two in `[2, MAX_SIZE]`.
pub(in crate::queues) proof fn rounded_slots_is_power_of_two(requested: u64)
    requires requested >= 2,
    ensures
        2 <= rounded_slots(requested) <= MAX_SIZE,
        exists |shift: nat| shift <= 30 && rounded_slots(requested) == #[trigger] pow2(shift),
{
    max_size_power();
    if requested >= MAX_SIZE {
        assert(rounded_slots(requested) == pow2(30));
    } else {
        let below = (requested - 1) as u64;
        axiom_u64_leading_zeros(below);
        let width = (64 - u64_leading_zeros(below)) as u32;
        rounding_exponent(below, width);
        assert(rounded_slots(requested) == pow2(width as nat));
        if width < 30 {
            lemma_pow2_strictly_increases(width as nat, 30);
        }
        assert(below >= 1);
        assert(pow2(width as nat) > below);
    }
}

pub(in crate::queues) proof fn rounding_exponent(below: u64, width: u32)
    requires
        below < MAX_SIZE,
        width == 64 - u64_leading_zeros(below),
    ensures
        width <= 30,
        below < pow2(width as nat),
        width > 0 ==> pow2((width - 1) as nat) <= below,
{
    axiom_u64_leading_zeros(below);
    if below == 0 {
        reveal(pow);
    } else {
        let top = (width - 1) as u64;
        let high_bit = below >> top;
        assert(high_bit & 1 != 0);
        assert(high_bit != 0) by (bit_vector)
            requires high_bit & 1 != 0;
        lemma_u64_shr_is_div(below, top);
        lemma_pow2_pos(top as nat);
        assert(pow2(top as nat) <= below) by (nonlinear_arith)
            requires 0 < pow2(top as nat), (below as nat) / pow2(top as nat) > 0,
                below >= 0;
        if width > 30 {
            if top > 30 {
                lemma_pow2_strictly_increases(30, top as nat);
            }
            max_size_power();
            assert(false);
        }
        assert(below >> width as u64 == 0);
        lemma_u64_shr_is_div(below, width as u64);
        lemma_pow2_pos(width as nat);
        lemma_small_div_converse(below as int, pow2(width as nat) as int);
    }
}

pub(in crate::queues) proof fn rounding_value(below: u64, width: u32, rounded: u64)
    requires
        width <= 30,
        below < pow2(width as nat),
        width > 0 ==> pow2((width - 1) as nat) <= below,
        rounded == 1u64 << width,
    ensures
        rounded == pow2(width as nat),
        1 <= rounded <= MAX_SIZE,
        below < rounded,
        rounded == 1 || rounded / 2 <= below,
{
    max_size_power();
    if width < 30 {
        lemma_pow2_strictly_increases(width as nat, 30);
    }
    lemma_u64_shl_is_mul(1, width as u64);
    if width == 0 {
        reveal(pow);
    } else {
        vstd::arithmetic::power2::lemma_pow2_unfold(width as nat);
    }
}

pub(in crate::queues) proof fn ring_slot(position: u64, mask: u64, shift: nat)
    requires
        shift <= 30,
        mask as int == 2 * (pow2(shift) - 1),
    ensures
        (position & mask) >> 1 < pow2(shift),
        ((position & mask) >> 1) as nat == (position as nat / 2) % pow2(shift),
{
    lemma_pow2_pos(shift);
    let mask_slots = mask >> 1;
    assert(mask_slots == mask / 2) by (bit_vector)
        requires mask_slots == mask >> 1;
    assert(mask_slots == low_bits_mask(shift));
    assert((position & mask) >> 1 == (position >> 1) & mask_slots) by (bit_vector)
        requires mask_slots == mask >> 1;
    lemma_u64_pow2_no_overflow(shift);
    lemma_u64_low_bits_mask_is_mod(position >> 1, shift);
    assert(position >> 1 == position / 2) by (bit_vector);
    let divisor = pow2(shift) as u64;
    assert(((position & mask) >> 1) == (position >> 1) % divisor);
    assert((position >> 1) as nat == (position as nat) / 2);
    assert(((position >> 1) % divisor) as nat == ((position >> 1) as nat) % pow2(shift));
}

/// The signed ticket and its unsigned bit pattern address the same ring slot.
pub(in crate::queues) proof fn signed_slot(position: i64, bits: u64, shift: nat)
    requires shift <= 30, bits == position as u64,
    ensures (bits as int / 2) % pow2(shift) as int == (position as int / 2) % pow2(shift) as int,
{
    if position >= 0 {
        assert(bits as int == position as int);
    } else {
        let normalized = (position as i128 + 0x1_0000_0000_0000_0000i128) as i128;
        assert(bits == normalized as u64) by (bit_vector)
            requires position < 0, bits == position as u64,
                normalized == position as i128 + 0x1_0000_0000_0000_0000i128;
        assert(0 <= normalized <= u64::MAX);
        assert(bits as int == position as int + 0x1_0000_0000_0000_0000);

        let whole = position as int / 2;
        let extra = pow2(63) as int;
        lemma_fundamental_div_mod(position as int, 2);
        assert(pow2(63) == 0x8000_0000_0000_0000) by (compute);
        let low = position as int % 2;
        lemma_fundamental_div_mod_converse_mod(bits as int, 2, whole + extra, low);
        lemma_fundamental_div_mod(bits as int, 2);
        assert(bits as int / 2 == whole + extra);

        let slots = pow2(shift) as int;
        let cycles = pow2((63 - shift) as nat) as int;
        lemma_pow2_pos(shift);
        lemma_pow2_adds(shift, (63 - shift) as nat);
        lemma_fundamental_div_mod(whole, slots);
        let quotient = whole / slots;
        let remainder = whole % slots;
        assert(bits as int / 2 == slots * (quotient + cycles) + remainder) by (nonlinear_arith)
            requires bits as int / 2 == whole + extra, extra == slots * cycles,
                whole == slots * quotient + remainder;
        lemma_fundamental_div_mod_converse_mod(bits as int / 2, slots, quotient + cycles, remainder);
    }
}

/// Advancing a cached ring slot index by `count` wraps modulo the power-of-two ring length.
pub(in crate::queues) proof fn advance_ring_slot(
    idx: usize,
    count: u64,
    mask: u64,
    shift: nat,
    ticket: int,
)
    requires
        shift <= 30,
        mask as int == 2 * (pow2(shift) - 1),
        0 <= ticket,
        idx as int == ticket % pow2(shift) as int,
    ensures ({
        let next = ((idx as u64).wrapping_add(count) & (mask >> 1)) as usize;
        &&& next < pow2(shift)
        &&& next <= isize::MAX as usize
        &&& next as int == (ticket + count as int) % pow2(shift) as int
    }),
{
    max_size_power();
    lemma_pow2_pos(shift);
    if shift < 30 {
        lemma_pow2_strictly_increases(shift, 30);
    }
    let slots = pow2(shift) as int;
    let mask_slots = mask >> 1;
    assert(mask_slots == mask / 2) by (bit_vector)
        requires mask_slots == mask >> 1;
    assert(mask_slots == low_bits_mask(shift));
    let sum = (idx as u64).wrapping_add(count);
    let masked = sum & mask_slots;
    lemma_u64_pow2_no_overflow(shift);
    lemma_u64_low_bits_mask_is_mod(sum, shift);
    let divisor = pow2(shift) as u64;
    assert(masked == sum % divisor);
    assert(masked < pow2(shift));
    assert(masked < 1073741824);
    assert(masked <= usize::MAX);
    let next = masked as usize;
    assert(next <= isize::MAX as usize);
    let period = pow2(64) as int;
    assert(pow2(64) == 0x1_0000_0000_0000_0000) by (compute);
    let wrap: int = if idx as int + count as int >= period { 1int } else { 0int };
    assert(sum as int == idx as int + count as int - wrap * period);
    let cycles = pow2((64 - shift) as nat) as int;
    lemma_pow2_adds(shift, (64 - shift) as nat);
    lemma_fundamental_div_mod(ticket, slots);
    let q_ticket = ticket / slots;
    let q_sum = sum as int / slots;
    lemma_fundamental_div_mod(sum as int, slots);
    assert(ticket + count as int == (q_ticket + wrap * cycles + q_sum) * slots + masked as int) by (nonlinear_arith)
        requires
            ticket == slots * q_ticket + idx as int,
            sum as int == idx as int + count as int - wrap * period,
            period == slots * cycles,
            sum as int == slots * q_sum + masked as int;
    lemma_fundamental_div_mod_converse_mod(
        ticket + count as int, slots, q_ticket + wrap * cycles + q_sum, masked as int,
    );
}

} // verus!
