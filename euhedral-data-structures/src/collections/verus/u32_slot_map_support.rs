// verus: trusted
use euhedral_hashing::hasher_api::mix32;
use vstd::prelude::*;

verus! {

pub uninterp spec fn mixed_key(key: u32) -> u32;

pub assume_specification[mix32](key: u32) -> (hash: u32)
    ensures hash == mixed_key(key),
    opens_invariants none
    no_unwind
;


} // verus!
