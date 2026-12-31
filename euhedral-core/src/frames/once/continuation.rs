// verus: proven
use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn complete<F>(
    slot: &mut Option<F>,
    ran: bool,
    invoke: impl FnOnce(F, bool),
) -> (called: bool)
    requires
        *old(slot) matches Some(f) ==> invoke.requires((f, ran)),
    ensures
        final(slot).is_none(),
        called == old(slot).is_some(),
        *old(slot) matches Some(f) ==> invoke.ensures((f, ran), ()),
{
    if let Some(continuation) = slot.take() {
        invoke(continuation, ran);
        true
    } else {
        false
    }
}

} // verus!
