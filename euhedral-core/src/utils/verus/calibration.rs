// verus: trusted
//! Standard optimization barrier and the total order used by Duration::cmp.

use super::clock::nanos;
use std::time::Duration;
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;
use vstd::std_specs::slice::cmp_le;

verus! {

pub assume_specification<T>[std::hint::black_box::<T>](value: T) -> (out: T)
    ensures out == value,
;

#[verifier::external_body]
pub proof fn duration_order()
    ensures
        obeys_cmp::<Duration>(),
        Duration::obeys_cmp_spec(),
        forall|a: Duration, b: Duration|
            #[trigger] cmp_le(a, b) == (nanos(a) <= nanos(b)),
{}

} // verus!
