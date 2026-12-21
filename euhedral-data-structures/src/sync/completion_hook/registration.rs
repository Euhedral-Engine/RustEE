// verus: proven
//! Connects the registration decision and slot access to the same acquired view.

use super::{fired::FiredFlag, slot};
use crate::sync::claim_cell::ReleasedMessage;
use crate::sync::{ClaimCell, ClaimGuard};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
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
        final(guard).claim_view() == old(guard).claim_view(),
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
) -> ((taken, write, message): (Option<T>, Ghost<Event>, Tracked<ReleasedMessage>))
    requires guard.active(), guard.ready(view@),
    ensures
        taken == *guard.payload_value(),
        guard.cell().witnesses_release(message@, write@),
        message@.element().1.contains(view@),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let taken = slot::take(guard.borrow_payload_mut_with_view(Tracked(view)));
    let (write, message) = guard.release_with_view(order, Tracked(view));
    (taken, write, message)
}

#[inline]
pub(super) fn take_after_fire<T>(
    _fired: &FiredFlag,
    guard: ClaimGuard<'_, Option<T>>,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
) -> ((taken, write, message): (Option<T>, Ghost<Event>, Tracked<ReleasedMessage>))
    requires
        guard.active(),
        guard.ready(view@),
        _fired.timestamp(guard.claim_view()).is_some(),
        _fired.initial() < _fired.timestamp(guard.claim_view()).unwrap(),
    ensures
        taken == *guard.payload_value(),
        guard.cell().witnesses_release(message@, write@),
        _fired.timestamp(message@.element().1).is_some(),
        _fired.initial() < _fired.timestamp(message@.element().1).unwrap(),
    opens_invariants [guard.cell().namespace()]
    no_unwind
{
    let ghost acquired = guard.claim_view();
    let (taken, write, message) = take_and_release(guard, order, Tracked(view));
    proof {
        ThreadView::contains_trans(message@.element().1, view@, acquired);
        _fired.timestamp_monotone(acquired, message@.element().1);
    }
    (taken, write, message)
}

pub(super) proof fn acquired_firing_message<T>(
    fired: &FiredFlag,
    tracked guard: &ClaimGuard<'_, Option<T>>,
    tracked credit: OpenInvariantCredit,
    tracked message: &ReleasedMessage,
    write: Event,
)
    requires
        guard.active(),
        guard.cell().witnesses_release(*message, write),
        message.element().0 < guard.claim_timestamp(),
        fired.timestamp(message.element().1).is_some(),
        fired.initial() < fired.timestamp(message.element().1).unwrap(),
    ensures
        fired.timestamp(guard.claim_view()).is_some(),
        fired.initial() < fired.timestamp(guard.claim_view()).unwrap(),
    opens_invariants [guard.cell().namespace()]
{
    guard.acquire_includes_release(credit, message, write);
    fired.timestamp_monotone(message.element().1, guard.claim_view());
}

#[inline]
pub(super) fn finish<'a, T>(
    fired: &FiredFlag,
    slot: &'a ClaimCell<Option<T>>,
    mut guard: ClaimGuard<'a, Option<T>>,
    offered: T,
    order: &mut LocalOrder,
    Tracked(view): Tracked<ViewSeen>,
) -> ((result, callback, rechecked): (Result<(), T>, Option<T>, Ghost<bool>))
    requires
        fired.wf(),
        slot.wf(),
        guard.active(),
        guard.cell() == slot,
        guard.ready(view@),
    ensures
        result.is_err() ==> result == Err(offered),
        fired.timestamp(guard.claim_view()).is_some()
            && fired.initial() < fired.timestamp(guard.claim_view()).unwrap() ==> rechecked@,
    opens_invariants [fired.namespace(), slot.namespace()]
    no_unwind
{
    let result = install(&mut guard, offered, Tracked(view));
    let (_rechecked, claim, _, _, _, _, _, view) = fired.recheck_and_retry(slot, guard, order, Tracked(view));
    let callback = match claim {
        Some(guard) => take_and_release(guard, order, view).0,
        None => None,
    };
    (result, callback, Ghost(_rechecked))
}

} // verus!
