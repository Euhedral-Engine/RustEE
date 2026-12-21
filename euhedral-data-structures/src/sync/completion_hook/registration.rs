// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

use super::{fired::FiredFlag, slot};
use crate::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
pub(super) enum Registration<'a, T> {
    Run,
    Refused,
    Held(ClaimGuard<'a, Option<T>>),
}

#[inline]
pub(super) fn begin<'a, T>(
    fired: &FiredFlag,
    slot: &'a ClaimCell<Option<T>>,
    order: &mut LocalOrder,
) -> ((decision, view): (Registration<'a, T>, Tracked<ViewSeen>))
    requires
        fired.wf(),
        slot.wf(),
    ensures
        match decision {
            Registration::Held(guard) =>
                guard.active() && guard.cell() == slot && guard.ready(view@@),
            _ => true,
        },
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let tracked mut view = ViewSeen::new();
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    if already {
        return (Registration::Run, Tracked(view));
    }
    let (claim, _, _, _) = slot.try_claim_event(order, Tracked(&mut view));
    if let Some(guard) = claim {
        return (Registration::Held(guard), Tracked(view));
    }
    let (already, _, _) = fired.recheck(order, Tracked(&mut view));
    let decision = if already { Registration::Run } else { Registration::Refused };
    (decision, Tracked(view))
}

#[inline]
pub(super) fn install<T>(
    guard: &mut ClaimGuard<'_, Option<T>>,
    offered: T,
    Tracked(view): Tracked<ViewSeen>,
) -> (result: Result<(), T>)
    requires old(guard).active(), old(guard).ready(view@),
    ensures
        final(guard).active(),
        final(guard).ready(view@),
        final(guard).cell() == old(guard).cell(),
        match result {
            Ok(()) => old(guard).payload_value().is_none() && *final(guard).payload_value() == Some(offered),
            Err(refused) => refused == offered && *old(guard).payload_value() == *final(guard).payload_value(),
        },
    opens_invariants none
    no_unwind
{
    slot::register(guard.borrow_payload_mut_with_view(Tracked(view)), offered)
}

#[inline]
pub(super) fn take_and_release<T>(
    mut guard: ClaimGuard<'_, Option<T>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
) -> (taken: Option<T>)
    requires guard.active(), guard.ready(view@),
    ensures taken == *guard.payload_value(),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let taken = slot::take(guard.borrow_payload_mut_with_view(Tracked(view)));
    guard.release_with_view(order, Tracked(view));
    taken
}

#[inline]
pub(super) fn finish<'a, T>(
    fired: &FiredFlag,
    slot: &'a ClaimCell<Option<T>>,
    mut guard: ClaimGuard<'a, Option<T>>,
    offered: T,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
) -> ((result, callback): (Result<(), T>, Option<T>))
    requires
        fired.wf(),
        slot.wf(),
        guard.active(),
        guard.cell() == slot,
        guard.ready(view@),
    ensures
        result.is_err() ==> result == Err(offered),
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let result = install(&mut guard, offered, Tracked(view));
    let (_, claim, _, _, _, _, _, view) = fired.recheck_and_retry(slot, guard, order, Tracked(view));
    let callback = match claim {
        Some(guard) => take_and_release(guard, order, view),
        None => None,
    };
    (result, callback)
}

} // verus!
