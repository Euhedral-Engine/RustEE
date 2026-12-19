// expect: error error[E0603]: function `conjure_entries` is private
// The trusted step that makes entry tokens for plain callers is private, so a verified caller cannot mint entries it
// never entered.
use euhedral_data_structures::atomics::closable_count::conjure_entries;
use vstd::prelude::*;

verus! {

fn forge(c: &euhedral_data_structures::atomics::ClosableCount)
    requires
        c.wf(),
{
}

} // verus!
