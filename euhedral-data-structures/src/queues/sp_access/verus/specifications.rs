// verus: trusted
//! The standard library's spin hint: it changes no queue state.

use vstd::prelude::*;

verus! {

/// The hint tells the processor the thread is waiting. It has no postcondition, so a caller
/// learns nothing from it and the hint costs a verified loop no fact.
pub assume_specification[std::hint::spin_loop]()
    opens_invariants none
    no_unwind
;

} // verus!
