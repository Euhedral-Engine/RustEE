// verus: proven
//! Transfers each boxed value to the slot, the caller, or its destructor.

#[cfg(verus_keep_ghost)]
use super::handoff::no_superseding_write;
use super::types::TerminalCut;
use super::types::{Observation, ValueAuth, ValueWitness};
use super::{boxes, boxes::Disposal, head::Head};
use crate::sync::claim_cell::FailedRead;
#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::ReleaseOwner;
use crate::sync::{ClaimCell, ClaimGuard};
use core::ptr;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::thread::IsThread;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, records, sequenced_before};

verus! {

type Published<T> = (Observation, ValueWitness<T>);
type Retired<T> = (Tracked<Observation>, Tracked<Option<Disposal<T>>>);
type Publication<T> = (
    Tracked<Published<T>>, Retired<T>, Ghost<Option<Event>>, Tracked<Option<IsThread>>, Tracked<ViewSeen>,
);
type Taken<T> = (Option<T>, Tracked<Observation>, Tracked<Option<ValueAuth<T>>>, Tracked<ViewSeen>);
type Recheck = (bool, Tracked<Observation>, Ghost<Event>, Tracked<IsThread>);
pub(super) type Failure = (Ghost<Event>, FailedRead);
type StopPublication<'a, T, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Published<T>>, Ghost<Event>,
    Tracked<Option<Failure>>, Option<T>, Tracked<Option<Observation>>,
);
type StopCut<'a, S> = (Option<ClaimGuard<'a, S>>, Tracked<Observation>, Ghost<Option<(TerminalCut, nat)>>);
type StopRecheck<'a, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Observation>, Ghost<(Event, Event, Event)>, Tracked<Option<Failure>>,
);

#[inline]
pub(super) fn replace<T, const SC: bool>(
    head: &Head<T>, value: T, order: &mut LocalOrder,
) -> ((published, retired, event, thread, seen): Publication<T>)
    requires head.wf(),
    ensures
        published@.0.instance_id() == head.history_id(),
        published@.0.element().1 == Some(published@.1.id()),
        published@.1@@ == value,
        head.sees(seen@@, published@.0.element().0),
        retired.0@.instance_id() == head.history_id(),
        published@.0.element().0 == retired.0@.element().0 + 1,
        retired.0@.element().1 == if retired.1@.is_some() { Some(retired.1@.unwrap().id()) } else { None },
        SC == event@.is_some(),
        SC == thread@.is_some(),
        SC ==> {
            &&& records(*old(order), *final(order), thread@.unwrap(), event@.unwrap())
            &&& event@.unwrap().kind() == (EventKind::Write {
                location: head.loc(), timestamp: published@.0.element().0, seq_cst: true,
            })
        },
        !SC ==> *final(order) == *old(order),
{
    let ghost contents = value;
    let (raw, Tracked(live), Tracked(mut view)) = boxes::allocate(value);
    let tracked (authority, witness) = ValueAuth::new(Ghost(contents));
    proof { euhedral_weak_memory::thread_view::ThreadView::contains_refl(view@); }
    let (old, Tracked(removed), Tracked(previous), Tracked(written), event, thread) =
        head.swap::<SC>(raw, Tracked(Some((live, authority))), order, Tracked(&mut view), Ghost(None));
    let tracked discarded;
    if old.addr() != 0 {
        let tracked (lease, authority) = removed.tracked_unwrap();
        let Tracked(disposed) = boxes::dispose(old, Tracked(lease), Tracked(authority), Tracked(view));
        proof { discarded = Some(disposed); }
    } else {
        proof { discarded = None; }
    }
    (Tracked((written, witness)), (Tracked(previous), Tracked(discarded)), event, thread, Tracked(view))
}

#[inline]
pub(super) fn take<T>(
    head: &Head<T>, Tracked(prior): Tracked<Option<ViewSeen>>, Ghost(floor): Ghost<Option<nat>>,
) -> ((value, source, removed, seen): Taken<T>)
    requires
        head.wf(),
        floor.is_some() ==> prior.is_some() && head.sees(prior.unwrap()@, floor.unwrap()),
    ensures
        source@.instance_id() == head.history_id(),
        source@.element().1.is_some() == value.is_some(),
        floor.is_some() ==> floor.unwrap() <= source@.element().0,
        head.sees(seen@@, source@.element().0),
        value.is_some() == removed@.is_some(),
        value.is_some() ==> {
            &&& source@.element().1 == Some(removed@.unwrap().id())
            &&& value.unwrap() == removed@.unwrap()@@
        },
{
    let mut order = LocalOrder::begin();
    let tracked mut view = if prior.is_some() { prior.tracked_unwrap() } else { ViewSeen::new() };
    let (found, Tracked(read), _, _) = head.read::<false>(&mut order, Tracked(&mut view), Ghost(floor));
    if found.addr() == 0 {
        return (None, Tracked(read), Tracked(None), Tracked(view));
    }
    let (raw, Tracked(removed), Tracked(previous), _, _, _) =
        head.swap::<false>(ptr::null_mut(), Tracked(None), &mut order, Tracked(&mut view), Ghost(Some(read.element().0)));
    if raw.addr() == 0 {
        return (None, Tracked(previous), Tracked(None), Tracked(view));
    }
    let tracked (lease, authority) = removed.tracked_unwrap();
    let value = *boxes::into_box(raw, Tracked(lease), Tracked(view));
    (Some(value), Tracked(previous), Tracked(Some(authority)), Tracked(view))
}

#[inline]
pub(super) fn recheck<T>(head: &Head<T>, order: &mut LocalOrder, _prior: Tracked<Option<ViewSeen>>)
    -> ((empty, read, event, thread): Recheck)
    requires head.wf(),
    ensures
        read@.instance_id() == head.history_id(),
        empty == read@.element().1.is_none(),
        records(*old(order), *final(order), thread@, event@),
        event@.kind() == (EventKind::Load { location: head.loc(), source: read@.element().0 }),
    opens_invariants [head.namespace()]
    no_unwind
{
    let tracked mut view = if _prior@.is_some() { _prior.get().tracked_unwrap() } else { ViewSeen::new() };
    let (value, read, Ghost(event), Tracked(thread)) =
        head.read::<true>(order, Tracked(&mut view), Ghost(None));
    (value.addr() == 0, read, Ghost(event.unwrap()), Tracked(thread.tracked_unwrap()))
}

#[inline]
pub(super) fn destroy<T>(head: &mut Head<T>) -> ((last, disposed): Retired<T>)
    requires old(head).wf(),
    ensures
        !final(head).wf(),
        last@.instance_id() == old(head).history_id(),
        last@.element().1 == if disposed@.is_some() { Some(disposed@.unwrap().id()) } else { None },
{
    let (raw, Tracked(contents), Tracked(seen), last) = head.take_for_drop();
    let tracked disposed;
    if raw.addr() != 0 {
        let tracked (lease, authority) = contents.tracked_unwrap();
        let Tracked(receipt) = boxes::dispose(raw, Tracked(lease), Tracked(authority), Tracked(seen));
        proof { disposed = Some(receipt); }
    } else {
        proof { disposed = None; }
    }
    (last, Tracked(disposed))
}

#[allow(dead_code, reason = "checks the stop publisher's mailbox and claim operations")]
fn publish_stop<'a, T, S>(
    head: &Head<T>, slot: &'a ClaimCell<S>, value: T,
) -> ((guard, published, publication, failure, removed, source): StopPublication<'a, T, S>)
    requires head.wf(), slot.wf(),
    ensures
        published@.0.instance_id() == head.history_id(),
        published@.0.element().1 == Some(published@.1.id()),
        published@.1@@ == value,
        publication@.occurred(),
        publication@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        publication@.kind() == (EventKind::Write {
            location: head.loc(), timestamp: published@.0.element().0, seq_cst: true,
        }),
        guard.is_none() == failure@.is_some(),
        guard.is_some() == source@.is_some(),
        failure@.is_some() ==> {
            let (event, failed) = failure@.unwrap();
            &&& slot.witnesses_failure(failed, event@)
            &&& publication@.execution() == event@.execution()
            &&& sequenced_before(publication@, event@)
        },
        source@.is_some() ==> {
            &&& source@.unwrap().instance_id() == head.history_id()
            &&& published@.0.element().0 <= source@.unwrap().element().0
            &&& source@.unwrap().element().1.is_some() == removed.is_some()
            &&& source@.unwrap().element().1 == Some(published@.1.id()) ==> removed == Some(value)
        },
{
    let mut order = LocalOrder::begin();
    let (published, _, Ghost(publication), Tracked(publisher), Tracked(mut view)) =
        replace::<T, true>(head, value, &mut order);
    let ghost before = view@;
    let (guard, Ghost(attempt), Tracked(contender), Tracked(failed)) =
        slot.try_claim_event(&mut order, Tracked(&mut view));
    proof { publisher.tracked_unwrap().agrees(contender); }
    if guard.is_some() {
        proof { head.preserve_seen(before, view@, published@.0.element().0); }
        let (_value, _observation, Tracked(authority), _) =
            take(head, Tracked(Some(view)), Ghost(Some(published@.0.element().0)));
        proof {
            if _observation@.element().1 == Some(published@.1.id()) {
                authority.tracked_borrow().agree(&published.borrow().1);
            }
        }
        (guard, published, Ghost(publication.unwrap()), Tracked(None), _value, Tracked(Some(_observation.get())))
    } else {
        let tracked refusal = (Ghost(attempt), failed.tracked_unwrap());
        (guard, published, Ghost(publication.unwrap()), Tracked(Some(refusal)), None, Tracked(None))
    }
}

#[allow(dead_code, reason = "checks the claim owner's fenced mailbox recheck and retry")]
fn release_and_recheck<'a, T, S>(
    head: &Head<T>, slot: &'a ClaimCell<S>, guard: ClaimGuard<'a, S>,
) -> ((next, observation, events, failure): StopRecheck<'a, S>)
    requires
        head.wf(), slot.wf(),
        guard.cell() == slot, guard.active(), guard.custody_matches(),
        slot.valid(*guard.payload_value()),
        slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::standalone())),
    ensures
        observation@.instance_id() == head.history_id(),
        next.is_none() && failure@.is_none() ==> observation@.element().1.is_none(),
        events@.0.occurred(), events@.1.occurred(), events@.2.occurred(),
        events@.0.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        events@.0.execution() == events@.1.execution(),
        events@.0.execution() == events@.2.execution(),
        events@.1.kind() == EventKind::Fence,
        events@.2.kind() == (EventKind::Load { location: head.loc(), source: observation@.element().0 }),
        match events@.0.kind() {
            EventKind::Write { location, seq_cst, .. } => location == slot.location() && !seq_cst,
            _ => false,
        },
        sequenced_before(events@.0, events@.1),
        sequenced_before(events@.1, events@.2),
        failure@.is_some() ==> {
            let (event, failed) = failure@.unwrap();
            &&& slot.witnesses_failure(failed, event@)
            &&& events@.0.execution() == event@.execution()
            &&& sequenced_before(events@.1, event@)
        },
{
    let mut order = LocalOrder::begin();
    let (Ghost(unlock), Ghost(fence), Tracked(releaser), _view) = guard.release_seq_cst_event(&mut order);
    let (empty, observation, Ghost(read), Tracked(reader)) =
        recheck(head, &mut order, Tracked(Some(_view.get())));
    proof { releaser.agrees(reader); }
    let events = Ghost((unlock, fence, read));
    if empty {
        return (None, observation, events, Tracked(None));
    }
    let tracked mut view = ViewSeen::new();
    let (next, Ghost(retry), Tracked(contender), Tracked(failed)) =
        slot.try_claim_event(&mut order, Tracked(&mut view));
    let tracked failure;
    proof {
        reader.agrees(contender);
        failure = if failed.is_some() {
            euhedral_weak_memory::atomic_weak::full_fence::sequenced_before_transitive(fence, read, retry);
            Some((Ghost(retry), failed.tracked_unwrap()))
        } else {
            None
        };
    }
    (next, observation, events, Tracked(failure))
}

#[allow(dead_code, reason = "composes the stop publisher's refusal with the final claim owner's return")]
fn check_stop_release<'a, T, S>(
    head: &Head<T>,
    slot: &'a ClaimCell<S>,
    guard: ClaimGuard<'a, S>,
    Tracked(published): Tracked<&Observation>,
    Ghost(publication): Ghost<Event>,
    Tracked(failed): Tracked<&Failure>,
    Tracked(credits): Tracked<(OpenInvariantCredit, OpenInvariantCredit)>,
) -> ((next, observed, terminal): StopCut<'a, S>)
    requires
        head.wf(), slot.wf(),
        guard.cell() == slot, guard.active(), guard.custody_matches(),
        slot.valid(*guard.payload_value()),
        slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::standalone())),
        published.instance_id() == head.history_id(),
        published.element().1.is_some(),
        publication.occurred(),
        publication.kind() == (EventKind::Write {
            location: head.loc(), timestamp: published.element().0, seq_cst: true,
        }),
        slot.witnesses_failure(failed.1, failed.0@),
        publication.execution() == failed.0@.execution(),
        publication.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
        sequenced_before(publication, failed.0@),
    ensures
        terminal@.is_some() == next.is_none(),
        terminal@.is_some() ==> {
            let (cut, unlock) = terminal@.unwrap();
            !cut.claim_held && cut.claim_tip == unlock
                && no_superseding_write(cut.writes, published.element().0, observed@.element().0) ==> {
                &&& cut.writes.dom().contains(published.element().0 + 1)
                &&& cut.writes[published.element().0 + 1].is_none()
            }
        },
{
    let (next, observed, Ghost(events), Tracked(retry)) = release_and_recheck(head, slot, guard);
    let ghost terminal;
    proof {
        terminal = if next.is_none() {
            let (unlock, fence, read) = events;
            let time = match unlock.kind() {
                EventKind::Write { timestamp, .. } => timestamp,
                _ => arbitrary(),
            };
            let tracked retry = if retry.is_some() { Some(retry.tracked_borrow()) } else { None };
            let cut = super::handoff::stopped_at_final_release(
                head, slot, credits.0, credits.1, published, publication, failed,
                unlock, time, fence, read, observed.borrow(), retry,
            );
            Some((cut, time))
        } else {
            None
        };
    }
    (next, observed, Ghost(terminal))
}

} // verus!
