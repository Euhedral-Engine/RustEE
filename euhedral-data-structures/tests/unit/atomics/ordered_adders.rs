// verus: proven
#![cfg(verus_keep_ghost)]
//! Reductions over previously written stripes, including the zeroes after a reset.

use crate::atomics::{
    PaddedDoubleAdder, PaddedLongAdder, WordCursors, binary64_is_finite, wrapping_sum,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[verus_verify]
fn sum_and_reset_returns_the_previous_wrapping_sum() {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<i64>); }
    let adder = {
        proof_with! { Ghost(0), Ghost(1), Ghost(true) => Tracked(initial) }
        PaddedLongAdder::with_length(2)
    };
    proof_decl! {
        let tracked (mut view, mut cursors) = initial;
        let ghost array = adder.array();
        let ghost start = cursors;
        let ghost entry = view@;
    }
    proof! {
        array.logical_key(0);
        array.logical_key(1);
        assert(array.layout().shift() == 3);
        assert(array.physical_key(7).ordered() && array.physical_key(15).ordered());
        assert(array.physical_key(15).ready(cursors, view@));
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.add_at(0, i64::MAX);
    }
    proof! { array.retain_others(7, start, cursors, entry, view@); }
    proof_decl! {
        let ghost held = cursors;
        let ghost first_view = view@;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.increment_at(1);
    }
    proof! {
        array.retain_others(15, held, cursors, first_view, view@);
        assert(cursors[7]@.1 == i64::MAX && cursors[15]@.1 == 1);
    }
    proof_decl! { let ghost low; let ghost high; }
    let min = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(low) }
        adder.min()
    };
    let max = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(high) }
        adder.max()
    };
    proof! {
        assert(low.0[0] == i64::MAX && low.0[1] == 1);
        assert(high.0[0] == i64::MAX && high.0[1] == 1);
        assert(min == 1);
        assert(max == i64::MAX);
    }
    proof_decl! { let ghost prior; }
    let returned = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(prior) }
        adder.sum_and_reset()
    };
    proof! {
        reveal_with_fuel(wrapping_sum, 3);
        assert(prior.0[0] == i64::MAX && prior.0[1] == 1);
        assert(returned == i64::MIN);
        assert(array.logical_word(0).key().observed(cursors, 0));
        assert(array.logical_word(1).key().observed(cursors, 0));
    }
    proof_decl! { let ghost zeroes; }
    let remaining = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(zeroes) }
        adder.sum()
    };
    proof! {
        reveal_with_fuel(wrapping_sum, 3);
        assert(zeroes.0[0] == 0 && zeroes.0[1] == 0);
        assert(remaining == 0);
    }
}

#[verus_verify]
fn one_stripe_receives_the_thread_selected_add(value: i64) {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<i64>); }
    let adder = {
        proof_with! { Ghost(0), Ghost(1), Ghost(true) => Tracked(initial) }
        PaddedLongAdder::with_length(1)
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.add(value);
    }
    proof! { adder.array().logical_key(0); }
    let total = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.sum()
    };
    proof! {
        reveal_with_fuel(wrapping_sum, 2);
        assert(total == value);
    }
}

#[verus_verify]
fn nonfinite_stripes_are_skipped_and_reset() {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<u64>); }
    let adder = {
        proof_with! { Ghost(0), Ghost(1), Ghost(true) => Tracked(initial) }
        PaddedDoubleAdder::with_length(1)
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.fill(f64::from_bits(0x7ff8_0000_0000_0042u64));
    }
    proof! {
        adder.array().logical_key(0);
        assert(adder.array().logical_word(0).key().observed(cursors, 0x7ff8_0000_0000_0042u64));
    }
    proof_decl! { let ghost prior; }
    let total = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => Ghost(prior) }
        adder.sum_and_reset()
    };
    proof! {
        assert(!binary64_is_finite(0x7ff8_0000_0000_0042u64)) by (compute);
        assert(prior.0[0].to_bits_spec() == 0x7ff8_0000_0000_0042u64);
        assert(prior.2[1] == prior.2[0]);
        assert(total.to_bits_spec() == 0);
        assert(adder.array().logical_word(0).key().observed(cursors, 0));
    }
    let word = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        adder.get(0)
    };
    proof! { assert(word.to_bits_spec() == 0); }
}
