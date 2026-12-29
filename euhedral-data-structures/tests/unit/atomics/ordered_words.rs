// verus: proven
#![cfg(verus_keep_ghost)]
//! Real word operations under a single writer, including failed and successful comparisons.

use crate::atomics::{AtomicDouble, PaddedAtomicDouble, PaddedAtomicLong, WordCursors};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(next =>
    ensures next == vstd::wrapping::i64_specs::wrapping_add(value, 1),
)]
fn successor(value: i64) -> i64 {
    value.wrapping_add(1)
}

#[verus_verify]
fn ordered_updates_wrap_and_retain_a_mismatch(start: i64, other: i64) {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<i64>); }
    let word = {
        proof_with! { Ghost(0), Ghost(true) => Tracked(initial) }
        PaddedAtomicLong::new(start)
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    let fresh = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get()
    };
    proof! { assert(fresh == start); }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.set_release(other);
    }
    let read_back = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_acquire()
    };
    proof! { assert(read_back == other); }
    let mismatched = other.wrapping_add(1);
    let observed = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.compare_and_exchange(mismatched, 0)
    };
    proof! { assert(observed == other); }
    let won = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.compare_and_set(other, i64::MAX)
    };
    proof! { assert(won); }
    let previous = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_and_increment()
    };
    let wrapped = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_plain()
    };
    proof! { assert(previous == i64::MAX && wrapped == i64::MIN); }
    let restored = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.decrement_and_get()
    };
    proof! { assert(restored == i64::MAX); }
    let before = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_and_update(successor)
    };
    let after = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_opaque()
    };
    proof! { assert(before == i64::MAX);
    assert(after == i64::MIN); }
}

#[verus_verify]
fn exchange_matches_the_encoding(original: u64, other: u64, replacement: u64) {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<u64>); }
    let word = {
        proof_with! { Ghost(0), Ghost(true) => Tracked(initial) }
        AtomicDouble::new(f64::from_bits(original))
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    let result = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.compare_and_set(f64::from_bits(other), f64::from_bits(replacement))
    };
    proof! { assert(result == (original == other)); }
    let value = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get()
    };
    proof! { assert(value.to_bits_spec() == if result { replacement } else { original }); }
}

#[verus_verify]
fn padded_comparison_keeps_the_sign_of_zero() {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<u64>); }
    let padded = {
        proof_with! { Ghost(0), Ghost(true) => Tracked(initial) }
        PaddedAtomicDouble::new(f64::from_bits(0x8000_0000_0000_0000u64))
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    let word: &AtomicDouble = &padded;
    let old = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.compare_and_exchange(f64::from_bits(0), f64::from_bits(1))
    };
    let observed = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        word.get_acquire()
    };
    proof! {
        assert(old.to_bits_spec() == (0x8000_0000_0000_0000u64));
        assert(observed.to_bits_spec() == old.to_bits_spec());
    }
}
