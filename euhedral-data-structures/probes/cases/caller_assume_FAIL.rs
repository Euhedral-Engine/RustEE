// expect: error error: `assume`/`admit` not allowed with `--no-cheating`
// The suite runs with `--no-cheating`, so a caller that assumes what it cannot prove is refused.
use euhedral_data_structures::atomics::ClosableCount;
use vstd::prelude::*;

verus! {

fn assumes(c: &ClosableCount)
    requires
        c.wf(),
{
    assume(false);
}

} // verus!
