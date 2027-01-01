// verus: proven
use vstd::prelude::*;

verus! {

#[inline]
pub(crate) fn run(task: impl FnOnce())
    requires task.requires(()),
    ensures task.ensures((), ()),
{
    task();
}

} // verus!
