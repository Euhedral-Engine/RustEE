// verus: proven
//! Slot arithmetic of one life: positions a ring length apart share a slot, nearer ones do not.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::prelude::*;

verus! {

/// Two positions less than one ring apart name the same slot only if they are equal.
pub(super) proof fn same_slot_is_same_position(a: int, b: int, slots: int)
    requires 0 < slots, a % slots == b % slots, a - slots < b < a + slots,
    ensures a == b,
{
    lemma_fundamental_div_mod(a, slots);
    lemma_fundamental_div_mod(b, slots);
    let qa = a / slots;
    let qb = b / slots;
    let k = qa - qb;
    assert(a - b == slots * k) by (nonlinear_arith)
        requires a == slots * qa + a % slots, b == slots * qb + b % slots, a % slots == b % slots, k == qa - qb;
    assert(-slots < slots * k < slots);
    if k >= 1 {
        assert(slots * k >= slots) by (nonlinear_arith) requires k >= 1, slots > 0;
    }
    if k <= -1 {
        assert(slots * k <= -slots) by (nonlinear_arith) requires k <= -1, slots > 0;
    }
    assert(k == 0);
}

/// A position one ring before another shares its slot.
pub(super) proof fn one_ring_back_same_slot(p: int, slots: int)
    requires 0 < slots,
    ensures (p - slots) % slots == p % slots,
{
    lemma_mod_multiples_vanish(-1, p, slots);
    assert(slots * -1 + p == p - slots) by (nonlinear_arith);
}

} // verus!
