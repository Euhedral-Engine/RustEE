// verus: proven
use euhedral_data_structures::sync::Mailbox;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{MailboxCompleted, MailboxObservation, ValueAuth};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

/// Advances the served epoch when the installed snapshot must be woken.
#[inline]
pub(super) fn serve_epoch(served: &mut u64, epoch: u64, replaced_snapshot: bool) -> (wake: bool)
    ensures
        wake <==> epoch != *old(served) || (replaced_snapshot && epoch != 0),
        *final(served) == epoch,
{
    let wake = epoch != *served || (replaced_snapshot && epoch != 0);
    if wake {
        *served = epoch;
    }
    wake
}

} // verus!

/// Installs the exact snapshot removed from the mailbox, if one was pending.
#[inline]
#[verus_spec(replaced =>
    with -> outcome: Tracked<(MailboxObservation, Option<ValueAuth<T>>, ViewSeen, MailboxCompleted)>
    requires mailbox.wf(), mailbox.accepts(None),
    ensures
        outcome@.0.instance_id() == mailbox.history_id(),
        outcome@.0.element().1.is_some() == replaced,
        outcome@.1.is_some() == replaced,
        if replaced {
            &&& outcome@.0.element().1 == Some(outcome@.1.unwrap().id())
            &&& *final(installed) == outcome@.1.unwrap()@@
        } else {
            *final(installed) == *old(installed)
        },
    opens_invariants any
)]
pub(super) fn install_snapshot<T>(mailbox: &Mailbox<T>, installed: &mut T) -> bool {
    proof_decl! {
        let tracked mut cursor = None;
    }
    proof_with! { Tracked(None), Ghost(None), Tracked(&mut cursor) => Tracked(outcome) }
    let latest = mailbox.take();
    let replaced = if let Some(latest) = latest {
        *installed = latest;
        true
    } else {
        false
    };
    proof_with! { |= Tracked(outcome) }
    replaced
}
