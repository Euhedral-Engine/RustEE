// verus: trusted
//! Verus models of Rust's Ord and PartialOrd traits.

use std::cmp::Ordering;
use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;
use vstd::std_specs::cmp::PartialOrdSpec;

verus! {

pub open spec fn compare<K: Ord>(a: K, b: K) -> Ordering {
    a.cmp_spec(&b)
}

pub open spec fn models_rust_comparisons<K: Ord>() -> bool {
    &&& K::obeys_cmp_spec()
    &&& K::obeys_partial_cmp_spec()
    &&& forall|a: K, b: K| #[trigger] a.partial_cmp_spec(&b) == Some(compare(a, b))
}

} // verus!
