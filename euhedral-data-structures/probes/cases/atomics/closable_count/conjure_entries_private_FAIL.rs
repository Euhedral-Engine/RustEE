// expect: error error[E0432]: unresolved import `euhedral_data_structures::atomics::closable_count::conjure_entries`
// No step that makes entry tokens from nothing is left for a verified caller to reach: the public `leave` and
// `Leaving::add` take the entry tokens with the entries.
use euhedral_data_structures::atomics::closable_count::conjure_entries;
use vstd::prelude::*;

verus! {

fn forge(c: &euhedral_data_structures::atomics::ClosableCount)
    requires
        c.wf(),
{
}

} // verus!
