// expect: error error: precondition not satisfied
// A verified caller cannot hand a guard an entry it never entered.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use vstd::prelude::*;

verus! {

fn add_unentered(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked none = c.no_entries();
    let leaving = Leaving::new_proved(c);
    leaving.add_proved(1, Tracked(none));
}

} // verus!
