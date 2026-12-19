// expect: error error: duplicate specification for `euhedral_data_structures::atomics::closable_count::impl&%5::leave`
// A verified caller cannot give the plain `leave` a weaker precondition of its own: Verus already holds its specification.
use euhedral_data_structures::atomics::ClosableCount;
use vstd::prelude::*;

verus! {

pub assume_specification[ ClosableCount::leave ](count: &ClosableCount, entries: u64);

fn plain_leave_unentered(c: &ClosableCount) {
    c.leave(1);
}

} // verus!
