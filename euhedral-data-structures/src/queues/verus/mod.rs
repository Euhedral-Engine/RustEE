// verus: proven
pub(crate) mod ownership;
pub(super) mod queue_utils;

use vstd::prelude::*;

verus! {

#[verifier::opaque]
pub closed spec fn callback_identity<F>(_look: F) -> int {
    0
}

} // verus!
