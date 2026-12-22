// verus: proven
//! Spec projection for the native cache-line wrapper.

use crate::atomics::padding::CachePadded;
use vstd::prelude::*;

verus! {

pub open spec fn padded_inner<T>(padded: CachePadded<T>) -> T { padded.0 }

} // verus!
