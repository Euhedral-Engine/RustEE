// verus: proven

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::arithmetic::div_mod::rust_rem;
use vstd::prelude::*;

verus! {

/// Correcting a negative truncating remainder gives the Euclidean remainder.
pub proof fn euclidean_remainder(value: int, divisor: int, signed: int, corrected: int)
    requires
        divisor > 0,
        signed == rust_rem(value, divisor),
        corrected == if signed < 0 { signed + divisor } else { signed },
    ensures 0 <= corrected < divisor, corrected == value % divisor,
{
    if value >= 0 {
        assert(signed == value % divisor);
    } else {
        lemma_fundamental_div_mod(-value, divisor);
        let q = (-value) / divisor;
        assert(-value == divisor * q - signed);
        assert(divisor * q == q * divisor) by (nonlinear_arith);
        if signed == 0 {
            assert(value == (-q) * divisor + corrected) by (nonlinear_arith)
                requires corrected == 0, -value == q * divisor;
            lemma_fundamental_div_mod_converse_mod(value, divisor, -q, corrected);
        } else {
            assert(value == (-q - 1) * divisor + corrected) by (nonlinear_arith)
                requires corrected == signed + divisor, -value == q * divisor - signed;
            lemma_fundamental_div_mod_converse_mod(value, divisor, -q - 1, corrected);
        }
    }
}

} // verus!
