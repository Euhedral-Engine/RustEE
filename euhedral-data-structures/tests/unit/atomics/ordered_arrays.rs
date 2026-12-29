// verus: proven
#![cfg(verus_keep_ghost)]
//! Logical fills preserve a separately addressed padding word in physical mode.

use crate::atomics::{PaddedAtomicDoubleArray, PaddedAtomicLongArray, WordCursors};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[verus_verify]
fn fill_visits_both_elements_and_preserves_padding(sentinel: i64) {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<i64>); }
    let array = {
        proof_with! { Ghost(0), Ghost(1), Ghost(true) => Tracked(initial) }
        PaddedAtomicLongArray::with_options(2, false, false)
    };
    proof_decl! {
        let tracked (mut view, mut cursors) = initial;
        let ghost start = cursors;
        let ghost entry = view@;
    }
    proof! {
        let layout = array.layout();
        assert(layout.shift() == 3);
        assert(!layout.element_position(0)) by {
            assert forall|i: int| 0 <= i < 2 implies #[trigger] layout.logical_index(i) != 0 by {
                assert(i == 0 || i == 1);
            }
        }
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.set_release(0, sentinel);
    }
    proof! { array.retain_others(0, start, cursors, entry, view@); }
    proof_decl! { let ghost marked = cursors; }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.fill(i64::MAX);
    }
    proof! {
        assert(marked.dom().contains(0) && cursors[0] == marked[0]);
        array.logical_key(0);
        array.logical_key(1);
        assert(array.logical_word(0).key().observed(cursors, i64::MAX));
        assert(array.logical_word(1).key().observed(cursors, i64::MAX));
        assert(array.physical_key(15).ready(cursors, view@));
        assert(array.physical_key(15).ordered());
    }
    proof_decl! {
        let ghost filled = cursors;
        let ghost after_fill = view@;
    }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.increment_owned_release(7);
    }
    proof! { array.retain_others(7, filled, cursors, after_fill, view@); }
    proof! {
        assert(filled.dom().contains(15) && cursors[15] == filled[15]);
        assert(filled.dom().contains(0) && cursors[0] == filled[0]);
    }
    proof_decl! { let ghost after_increment = view@; }
    let first = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.get_acquire(7)
    };
    proof! {
        assert(first == i64::MIN);
        array.retain_others(7, cursors, cursors, after_increment, view@);
    }
    proof_decl! { let ghost after_first = view@; }
    let second = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.get_plain(15)
    };
    proof! {
        assert(second == i64::MAX);
        array.retain_others(15, cursors, cursors, after_first, view@);
    }
    let padding = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.get(0)
    };
    proof! { assert(padding == sentinel); }
}

#[verus_verify]
fn logical_exchange_compares_all_bits(original: u64, expected: u64, replacement: u64) {
    proof_decl! { let tracked initial: (ViewSeen, WordCursors<u64>); }
    let array = {
        proof_with! { Ghost(0), Ghost(1), Ghost(true) => Tracked(initial) }
        PaddedAtomicDoubleArray::new(2)
    };
    proof_decl! { let tracked (mut view, mut cursors) = initial; }
    {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.fill_release(f64::from_bits(original));
    }
    proof! {
        array.logical_key(1);
        assert(array.logical_word(1).key().observed(cursors, original));
    }
    let previous = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.compare_and_exchange(1, f64::from_bits(expected), f64::from_bits(replacement))
    };
    let final_word = {
        proof_with! { Tracked(&mut view), Tracked(&mut cursors) => _ }
        array.get(1)
    };
    proof! {
        assert(previous.to_bits_spec() == original);
        assert(final_word.to_bits_spec() == if original == expected { replacement } else { original });
    }
}
