// verus: proven
//! The proof that one value was destroyed.

use vstd::prelude::*;

verus! {

/// Proof that `value` was dropped. Only the trusted native drops mint it, so a proof that holds one has
/// destroyed the value rather than discarded its permission.
#[verifier::reject_recursive_types(T)]
pub tracked struct Dropped<T> {
    ghost value: T,
}

impl<T> Dropped<T> {
    pub closed spec fn value(self) -> T { self.value }
}

} // verus!
