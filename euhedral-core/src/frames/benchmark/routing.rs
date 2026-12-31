// verus: proven
use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn seed(ordered: bool, base: u64, index: u64) -> (seed: Option<u64>)
    ensures
        ordered ==> seed.is_none(),
        !ordered ==> (seed matches Some(value)
            && value as int == (base as int + index as int) % 0x1_0000_0000_0000_0000),
{
    if ordered {
        None
    } else {
        Some(base.wrapping_add(index))
    }
}

} // verus!
