// verus: proven
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::ReleaseOwner;
use euhedral_data_structures::sync::{ClaimCell, Mailbox};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{MailboxCompleted, MailboxObservation, ValueAuth};
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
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

verus! {

pub(super) struct WakeState<T> {
    pub(super) threads: T,
    pub(super) served_epoch: u64,
}

#[allow(dead_code, reason = "only Verus reads the wake drain receipt")]
pub(super) ghost enum DrainStep<T> {
    ClaimedElsewhere(euhedral_weak_memory::atomic_weak::full_fence::Event),
    Released {
        previous_snapshot: T,
        snapshot: T,
        incoming: Option<T>,
        old_epoch: u64,
        served: u64,
        observed: u64,
        notified: bool,
        release: euhedral_weak_memory::atomic_weak::full_fence::Event,
        fence: euhedral_weak_memory::atomic_weak::full_fence::Event,
        recheck: Option<(euhedral_weak_memory::atomic_weak::full_fence::Event, bool)>,
    },
}


} // verus!

#[verus_spec(done =>
    with -> step: Ghost<DrainStep<T>>
    requires
        slot.wf(), slot.shared_access(),
        mailbox.wf(), mailbox.accepts(None),
        forall|state: WakeState<T>| #[trigger] slot.valid(state),
        forall|state: WakeState<T>| #[trigger] slot.valid_release(state, Some(ReleaseOwner::standalone())),
        read_epoch.requires(()),
        forall|snapshot: &T| #[trigger] notify.requires((snapshot,)),
    ensures
        match step@ {
            DrainStep::ClaimedElsewhere(attempt) => {
                &&& done
                &&& attempt.occurred()
                &&& attempt.execution() == execution()
                &&& match attempt.kind() {
                    EventKind::FailedCas { location, .. } => location == slot.location(),
                    _ => false,
                }
            },
            DrainStep::Released { previous_snapshot, snapshot, incoming, old_epoch, served, observed, notified, release, fence, recheck } => {
                &&& snapshot == incoming.unwrap_or(previous_snapshot)
                &&& read_epoch.ensures((), served)
                &&& read_epoch.ensures((), observed)
                &&& notified == (old_epoch != served || (incoming.is_some() && served != 0))
                &&& notified ==> notify.ensures((&snapshot,), ())
                &&& release.occurred() && fence.occurred()
                &&& release.execution() == execution() && fence.execution() == execution()
                &&& fence.kind() == EventKind::Fence
                &&& match release.kind() {
                    EventKind::Write { location, seq_cst, .. } => location == slot.location() && !seq_cst,
                    _ => false,
                }
                &&& sequenced_before(release, fence)
                &&& recheck.is_some() == (served == observed)
                &&& match recheck {
                    Some((event, empty)) => {
                        &&& event.occurred()
                        &&& event.execution() == execution()
                        &&& match event.kind() {
                            EventKind::Load { location, .. } => location == mailbox.loc(),
                            _ => false,
                        }
                        &&& sequenced_before(fence, event)
                        &&& done == empty
                    },
                    None => !done,
                }
            },
        },
    opens_invariants any
)]
pub(super) fn drain_step<T>(
    slot: &ClaimCell<WakeState<T>>,
    mailbox: &Mailbox<T>,
    read_epoch: impl Fn() -> u64,
    notify: impl FnOnce(&T),
) -> bool {
    let mut order = LocalOrder::begin();
    proof_decl! { let tracked mut seen = ViewSeen::new(); }
    let (guard, _attempt, _thread, _) = verus_exec_expr! {
        slot.try_claim_event(&mut order, Tracked(&mut seen))
    };
    if let Some(mut state) = guard {
        proof_decl! {
            let ghost old_epoch = state.payload_value().served_epoch;
            let ghost previous_snapshot = state.payload_value().threads;
            let ghost mut recheck = None;
        }
        proof_with! { => Tracked(_taken) }
        let replaced = install_snapshot(mailbox, &mut state.threads);
        let epoch = read_epoch();
        let notified = serve_epoch(&mut state.served_epoch, epoch, replaced);
        if notified {
            notify(&state.threads);
        }
        proof_decl! { let ghost snapshot = state.payload_value().threads; }
        let served = state.served_epoch;
        let (_release, _fence, _thread, _, _) = state.release_seq_cst_event(&mut order);
        let observed = read_epoch();
        let done = if observed == served {
            let (empty, _read, _event, _reader) = verus_exec_expr! {
                mailbox.is_empty_seq_cst_event(&mut order, Tracked(None))
            };
            proof! {
                _thread.get().agrees(_reader.get());
                recheck = Some((_event@, _read@.element().1.is_none()));
            }
            empty
        } else {
            false
        };
        proof_decl! {
            let ghost incoming = match _taken.1 {
                Some(value) => Some(value@@),
                None => None,
            };
            let ghost step = DrainStep::Released {
                previous_snapshot, snapshot, incoming, old_epoch, served, observed, notified,
                release: _release@, fence: _fence@, recheck,
            };
        }
        proof_with! { |= Ghost(step) }
        done
    } else {
        proof_decl! { let ghost step = DrainStep::ClaimedElsewhere(_attempt@); }
        proof_with! { |= Ghost(step) }
        true
    }
}
