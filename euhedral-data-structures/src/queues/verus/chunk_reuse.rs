// verus: proven
//! Logical positions for the unsigned chunk reuse ring.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::div_mod::lemma_small_div_converse;
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::arithmetic::div_mod::lemma_sub_mod_noop;
use vstd::arithmetic::power2::lemma_pow2_adds;
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::bits::lemma_unsigned_int_max_is_pow2_minus_1;
use vstd::bits::lemma_usize_low_bits_mask_is_mod;
use vstd::bits::lemma_usize_pow2_no_overflow;
use vstd::bits::lemma_usize_shl_is_mul;
use vstd::bits::lemma_usize_shr_is_div;
use vstd::bits::low_bits_mask;
use vstd::prelude::*;
use vstd::std_specs::bits::axiom_usize_leading_zeros;
use vstd::std_specs::bits::usize_leading_zeros;

verus! {

pub(in crate::queues) open spec fn word_modulus() -> int {
    usize::MAX as int + 1
}

pub(in crate::queues) open spec fn counter(position: int) -> usize {
    (position % word_modulus()) as usize
}

pub(in crate::queues) open spec fn capacity_fits(max: usize) -> bool {
    max <= pow2((usize::BITS - 1) as nat)
}

pub(in crate::queues) proof fn capacity_limit()
    ensures
        0 < usize::BITS,
        0 < pow2((usize::BITS - 1) as nat),
{
    lemma_pow2_pos((usize::BITS - 1) as nat);
}

pub(in crate::queues) proof fn rounding_width(below: usize, width: u32)
    requires width == usize::BITS - usize_leading_zeros(below),
    ensures
        width <= usize::BITS,
        below < pow2(width as nat),
        width > 0 ==> pow2((width - 1) as nat) <= below,
        width < usize::BITS <==> below < pow2((usize::BITS - 1) as nat),
{
    axiom_usize_leading_zeros(below);
    if width == 0 {
        assert(below == 0);
        lemma_pow2_pos(0);
    } else {
        let top = (width - 1) as usize;
        let leading = usize_leading_zeros(below);
        assert(top == ((usize::BITS as usize - 1) - leading as usize) as usize);
        assert((below >> top) & 1 != 0);
        lemma_usize_shr_is_div(below, top);
        let high = below >> top;
        assert(high != 0) by (bit_vector) requires high & 1 != 0;
        let place = pow2(top as nat);
        lemma_pow2_pos(top as nat);
        assert(place <= below) by (nonlinear_arith)
            requires 0 < place, below >= 0, below as int / place as int > 0;
        if width < usize::BITS {
            assert(below >> (width as usize) == 0);
            lemma_usize_shr_is_div(below, width as usize);
            lemma_pow2_pos(width as nat);
            assert(below as int / pow2(width as nat) as int == 0);
            lemma_small_div_converse(below as int, pow2(width as nat) as int);
        } else {
            word_modulus_is_power_of_two();
        }
    }

    if width < usize::BITS - 1 {
        lemma_pow2_strictly_increases(width as nat, (usize::BITS - 1) as nat);
    }
}

pub(in crate::queues) proof fn rounding_length(below: usize, width: u32, length: usize)
    requires
        width < usize::BITS,
        below < pow2(width as nat),
        width > 0 ==> pow2((width - 1) as nat) <= below,
        length == 1usize << width,
    ensures
        length == pow2(width as nat),
        below < length,
        length == 1 || length / 2 <= below,
{
    lemma_usize_pow2_no_overflow(width as nat);
    lemma_usize_shl_is_mul(1, width as usize);
    if width == 0 {
        reveal(vstd::arithmetic::power::pow);
    } else {
        lemma_pow2_unfold(width as nat);
    }
}

pub(in crate::queues) proof fn wrapping_distance(head: int, tail: int)
    requires 0 <= tail - head < word_modulus(),
    ensures counter(tail).wrapping_sub(counter(head)) == tail - head,
{
    let modulus = word_modulus();
    let offset = tail - head;
    let head_phase = head % modulus;
    lemma_fundamental_div_mod(head, modulus);
    if head_phase + offset < modulus {
        lemma_fundamental_div_mod_converse_mod(tail, modulus, head / modulus, head_phase + offset);
    } else {
        lemma_fundamental_div_mod_converse_mod(
            tail, modulus, head / modulus + 1, head_phase + offset - modulus,
        );
    }
}

pub(in crate::queues) proof fn wrapping_successor(position: int)
    ensures counter(position).wrapping_add(1) == counter(position + 1),
{
    let modulus = word_modulus();
    let phase = position % modulus;
    lemma_fundamental_div_mod(position, modulus);
    if phase + 1 < modulus {
        lemma_fundamental_div_mod_converse_mod(position + 1, modulus, position / modulus, phase + 1);
    } else {
        lemma_fundamental_div_mod_converse_mod(position + 1, modulus, position / modulus + 1, 0);
    }
}

proof fn word_modulus_is_power_of_two()
    ensures word_modulus() == pow2(usize::BITS as nat),
{
    lemma_unsigned_int_max_is_pow2_minus_1();
    if usize::BITS == 32 {
        assert(usize::MAX as int == u32::MAX as int);
    } else {
        assert(usize::BITS == 64);
        assert(usize::MAX as int == u64::MAX as int);
    }
}

pub(in crate::queues) proof fn cell_identity(position: int, shift: nat, mask: usize)
    requires shift < usize::BITS, mask == pow2(shift) - 1,
    ensures
        (counter(position) & mask) as int == position % pow2(shift) as int,
        (counter(position) & mask) < pow2(shift),
{
    let len = pow2(shift);
    let bits = usize::BITS as nat;
    let multiple = pow2((bits - shift) as nat);
    lemma_pow2_adds(shift, (bits - shift) as nat);
    word_modulus_is_power_of_two();
    lemma_usize_pow2_no_overflow(shift);
    lemma_pow2_pos((bits - shift) as nat);
    let position_word = counter(position);
    assert(mask == low_bits_mask(shift) as usize);
    lemma_usize_low_bits_mask_is_mod(position_word, shift);
    assert((position_word & mask) == position_word % (len as usize));
    assert((position_word & mask) as int == (position_word as int) % (len as int));
    let period = word_modulus();
    let phase = position % period;
    let turns = position / period;
    let cell_turns = turns * multiple as int;
    lemma_fundamental_div_mod(position, period);
    assert(turns * period == cell_turns * len as int) by (nonlinear_arith)
        requires period == len * multiple, cell_turns == turns * multiple;
    let divisor = len as int;
    assert(position == divisor * cell_turns + phase);
    lemma_mod_multiples_vanish(cell_turns, phase, divisor);
    assert(position % divisor == phase % divisor);
    assert(position_word as int == phase);
}

pub(super) proof fn distinct_occupied_cells(first: int, second: int, shift: nat, mask: usize)
    requires
        shift < usize::BITS,
        mask == pow2(shift) - 1,
        0 < second - first < pow2(shift),
    ensures (counter(first) & mask) != (counter(second) & mask),
{
    let len = pow2(shift) as int;
    cell_identity(first, shift, mask);
    cell_identity(second, shift, mask);
    assert(len > 0);
    let gap = (second - first) as nat;
    lemma_sub_mod_noop(second, first, len);
    lemma_small_mod(gap, len as nat);
    assert((second - first) % len == gap);
    assert(((second % len) - (first % len)) % len == gap);
    lemma_small_mod(0, len as nat);
    if first % len == second % len {
        assert(((second % len) - (first % len)) % len == 0);
        assert(false);
    }
}

/// A later head sample preserves the writer's available window.
pub(super) proof fn push_window(head_floor: int, head_sample: int, head: int, tail: int, max: usize)
    requires head_floor <= head_sample <= head <= tail, tail - head_floor <= max,
    ensures
        counter(tail).wrapping_sub(counter(head_sample)) == tail - head_sample,
        tail - head_sample < max ==> tail + 1 - head <= max,
        tail - head_sample < max ==> tail + 1 - head_sample <= max,
{
    wrapping_distance(head_sample, tail);
}

/// The reader can take a cell only when a coherent tail sample covers its generation.
pub(super) proof fn pop_window(head: int, tail_floor: int, tail_sample: int, tail: int, max: usize)
    requires head <= tail_floor <= tail_sample <= tail, tail - head <= max,
    ensures
        (counter(head) == counter(tail_sample)) <==> head == tail_sample,
        counter(head) != counter(tail_sample) ==> head + 1 <= tail_sample,
        counter(head) != counter(tail_sample) ==> head + 1 <= tail,
{
    wrapping_distance(head, tail_sample);
}

/// A successful stage addresses a different cell from every live entry.
pub(super) proof fn stage_cell(live: int, head: int, tail: int, max: usize, shift: nat, mask: usize)
    requires
        head <= live < tail,
        tail - head < max <= pow2(shift),
        shift < usize::BITS,
        mask == pow2(shift) - 1,
    ensures (counter(live) & mask) != (counter(tail) & mask),
{
    distinct_occupied_cells(live, tail, shift, mask);
}

/// Exclusive teardown visits every live position, including a window straddling wrap.
pub(super) proof fn teardown_step(at: int, head: int, tail: int, max: usize)
    requires head <= at <= tail, tail - head <= max,
    ensures
        (counter(at) == counter(tail)) <==> at == tail,
        at < tail ==> head <= at + 1 <= tail,
        counter(at).wrapping_add(1) == counter(at + 1),
{
    wrapping_distance(at, tail);
    wrapping_successor(at);
}

} // verus!
