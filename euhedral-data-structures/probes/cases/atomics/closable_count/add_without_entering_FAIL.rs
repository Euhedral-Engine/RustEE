// expect: error error: precondition not satisfied
// A verified caller cannot hand a guard an entry it never entered.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use vstd::prelude::*;

verus! {

fn add_unentered() {
    let c = ClosableCount::new();
    let tracked none = c.no_entries();
    let leaving = Leaving::new_proved(&c, Ghost(3));
    leaving.add_proved(1, Tracked(none));
}

} // verus!
