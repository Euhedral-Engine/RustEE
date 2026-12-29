// verus: trusted
//! The platform query for available CPUs.

use std::thread::available_parallelism;
use vstd::prelude::*;

verus! {

/// Exposes the optional size of the platform's current CPU availability set.
#[verifier::external_body]
pub(super) fn available_stripes() -> (length: Option<usize>)
    ensures length matches Some(count) ==> 0 < count <= (i32::MAX as usize) / 2,
    opens_invariants none
{
    available_parallelism().ok().map(|count| count.get())
}

} // verus!
