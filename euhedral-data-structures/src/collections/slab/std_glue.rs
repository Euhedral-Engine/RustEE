// verus: trusted
//! Capacity of Rust's growable vector, which its Verus sequence view does not record.

use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn vec_capacity<T>(values: &Vec<T>) -> (capacity: usize)
    ensures capacity >= values@.len(),
{
    values.capacity()
}

} // verus!
