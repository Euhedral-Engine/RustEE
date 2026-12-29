// verus: trusted
//! Standard-library operations used by the collection proofs.

use std::mem::replace;
use vstd::prelude::*;

verus! {

#[verifier::external_fn_specification]
pub fn replace_value<T>(destination: &mut T, value: T) -> (previous: T)
    ensures
        previous == *old(destination),
        *final(destination) == value,
    opens_invariants none
    no_unwind
{
    replace(destination, value)
}

} // verus!
