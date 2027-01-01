// verus: trusted
//! Native panic formatting for an invalid weight.

use vstd::prelude::*;

verus! {

#[cold]
#[verifier::external_body]
pub(super) fn invalid_weight(alpha: f64) -> !
    requires !(alpha > 0.0 && alpha <= 1.0),
{
    panic!("alpha must be in (0, 1], got {alpha}")
}

} // verus!
