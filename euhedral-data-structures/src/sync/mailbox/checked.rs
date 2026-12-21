// verus: proven
//! Transfers each boxed value to the slot, the caller, or its destructor.

#[cfg(verus_keep_ghost)]
use super::head::Action;
use super::types::{ClaimSnapshot, ExchangeStep};
use super::types::{Observation, ValueAuth, ValueWitness};
use super::{
    boxes,
    boxes::Disposal,
    head::{Completed, DropReady, Head, Ticket},
};
#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::ReleaseOwner;
use crate::sync::claim_cell::{FailedRead, ReleasedMessage};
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
    Tracked<Published<T>>, Retired<T>, Ghost<Option<Event>>, Tracked<Option<IsThread>>, Tracked<ViewSeen>, Tracked<Completed>,
);
type Taken<T> = (Option<T>, Tracked<Observation>, Tracked<Option<ValueAuth<T>>>, Tracked<ViewSeen>, Tracked<Completed>);
type Recheck = (bool, Tracked<Observation>, Ghost<Event>, Tracked<IsThread>);
pub(super) type Failure = (Ghost<Event>, FailedRead);
type StopPublication<'a, T, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Published<T>>, Ghost<Event>,
    Tracked<Option<Failure>>, Option<T>, Tracked<Option<Observation>>,
);
type Terminal = (ClaimSnapshot, Option<ExchangeStep>);
type StopCut<'a, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Observation>, Tracked<ReleasedMessage>, Tracked<Option<Terminal>>,
);
type StopRecheck<'a, S> = (
    Option<ClaimGuard<'a, S>>, Tracked<Observation>, Ghost<(Event, Event, Event)>, Tracked<ReleasedMessage>, Tracked<Option<Failure>>,
);

#[inline]
pub(super) fn replace<T, const SC: bool>(
    head: &Head<T>, value: T, order: &mut LocalOrder, ticket: Tracked<Ticket>,
) -> ((published, retired, event, thread, seen, completed): Publication<T>)
    requires head.wf(), ticket@.owner() == head.history_id(),
    ensures
        completed@.ticket() == ticket@,
        completed@.action() == (Action::Swap { source: retired.0@.element(), written: published@.0.element() }),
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
    opens_invariants [head.namespace()]
{
    let ghost contents = value;
    let (raw, Tracked(live), Tracked(mut view)) = boxes::allocate(value);
    let tracked (authority, witness) = ValueAuth::new(Ghost(contents));
    proof { euhedral_weak_memory::thread_view::ThreadView::contains_refl(view@); }
    let (old, Tracked(removed), Tracked(previous), Tracked(written), event, thread, completed) =
        head.swap::<SC>(raw, Tracked(Some((live, authority))), order, Tracked(&mut view), Ghost(None), ticket);
    let tracked discarded;
    if old.addr() != 0 {
        let tracked (lease, authority) = removed.tracked_unwrap();
        let Tracked(disposed) = boxes::dispose(old, Tracked(lease), Tracked(authority), Tracked(view));
        proof { discarded = Some(disposed); }
    } else {
        proof { discarded = None; }
    }
    (Tracked((written, witness)), (Tracked(previous), Tracked(discarded)), event, thread, Tracked(view), completed)
}

#[inline]
pub(super) fn take<T>(
    head: &Head<T>, Tracked(prior): Tracked<Option<ViewSeen>>, Ghost(floor): Ghost<Option<nat>>, _ticket: Tracked<Ticket>,
) -> ((value, source, removed, seen, completed): Taken<T>)
    requires
        head.wf(),
        _ticket@.owner() == head.history_id(),
        floor.is_some() ==> prior.is_some() && head.sees(prior.unwrap()@, floor.unwrap()),
    ensures
        source@.instance_id() == head.history_id(),
        completed@.ticket() == _ticket@,
        match completed@.action() {
            Action::EmptyRead(stamp) => value.is_none() && source@.element() == (stamp, None),
            Action::Swap { source: predecessor, written } =>
                source@.element() == predecessor && written.0 == predecessor.0 + 1 && written.1.is_none(),
        },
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
    let (found, Tracked(read), _, _, Tracked(done), Tracked(pending)) =
        head.read::<false>(&mut order, Tracked(&mut view), Ghost(floor), Tracked(Some(_ticket.get())));
    if found.addr() == 0 {
        return (None, Tracked(read), Tracked(None), Tracked(view), Tracked(done.tracked_unwrap()));
    }
    let (raw, Tracked(removed), Tracked(previous), _, _, _, completed) =
        head.swap::<false>(ptr::null_mut(), Tracked(None), &mut order, Tracked(&mut view),
            Ghost(Some(read.element().0)), Tracked(pending.tracked_unwrap()));
    if raw.addr() == 0 {
        return (None, Tracked(previous), Tracked(None), Tracked(view), completed);
    }
    let tracked (lease, authority) = removed.tracked_unwrap();
    let value = *boxes::into_box(raw, Tracked(lease), Tracked(view));
    (Some(value), Tracked(previous), Tracked(Some(authority)), Tracked(view), completed)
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
    let (value, read, Ghost(event), Tracked(thread), _, _) =
        head.read::<true>(order, Tracked(&mut view), Ghost(None), Tracked(None));
    (value.addr() == 0, read, Ghost(event.unwrap()), Tracked(thread.tracked_unwrap()))
}

#[inline]
pub(super) fn destroy<T>(head: &mut Head<T>, ready: Tracked<DropReady<T>>) -> ((last, disposed): Retired<T>)
    requires old(head).detached(), ready@.valid(), ready@.loc() == old(head).loc(),
        ready@.last().instance_id() == old(head).history_id(),
    ensures
        final(head).detached(),
        final(head).history_id() == old(head).history_id(),
        last@ == ready@.last(),
        last@.element().1 == if disposed@.is_some() { Some(disposed@.unwrap().id()) } else { None },
    opens_invariants none
{
    let (raw, Tracked(contents), Tracked(seen), last) = head.take_for_drop(ready);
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

#[allow(dead_code, reason = "composes publications, replacement, take and original-slot disposal")]
fn check_value_handoffs<T>(head: &mut Head<T>, first: T, second: T, last: T)
    requires old(head).wf(),
    ensures final(head).detached(),
{
    let mut order = LocalOrder::begin();
    let (Tracked(original), _, _, _, _, _) =
        replace::<T, false>(head, first, &mut order, head.begin());
    let (Tracked(latest), (Tracked(displaced), Tracked(disposed)), _, _, Tracked(view), _) =
        replace::<T, false>(head, second, &mut order, head.begin());
    proof {
        if displaced.element().0 == original.0.element().0 {
            head.same_write(&displaced, &original.0);
            disposed.tracked_borrow().agrees(&original.1);
            assert(disposed.unwrap().value() == first);
        }
    }
    let (_taken, Tracked(source), Tracked(removed), _, Tracked(completed)) =
        take(head, Tracked(Some(view)), Ghost(Some(latest.0.element().0)), head.begin());
    proof {
        if source.element().0 == latest.0.element().0 {
            head.same_write(&source, &latest.0);
            removed.tracked_borrow().agree(&latest.1);
            assert(_taken == Some(second));
            assert(completed.action() == (Action::Swap {
                source: latest.0.element(), written: (latest.0.element().0 + 1, None),
            }));
        }
    }
    let (Tracked(pending), _, _, _, _, _) =
        replace::<T, false>(head, last, &mut order, head.begin());
    let ready = head.prepare_drop();
    let (Tracked(original_slot), Tracked(disposed)) = destroy(head, ready);
    proof {
        if original_slot.element().0 == pending.0.element().0 {
            head.same_write(&original_slot, &pending.0);
            disposed.tracked_borrow().agrees(&pending.1);
            assert(disposed.unwrap().value() == last);
        }
    }
}

// The same receipt composition applies when Box placements can have equal addresses.
#[allow(dead_code, reason = "checks the handoff with zero-sized boxed values")]
fn check_zst_handoffs(head: &mut Head<()>)
    requires old(head).wf(),
    ensures final(head).detached(),
{
    check_value_handoffs(head, (), (), ());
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
    let (published, _, Ghost(publication), Tracked(publisher), Tracked(mut view), _) =
        replace::<T, true>(head, value, &mut order, head.begin());
    let ghost before = view@;
    let (guard, Ghost(attempt), Tracked(contender), Tracked(failed)) =
        slot.try_claim_event(&mut order, Tracked(&mut view));
    proof { publisher.tracked_unwrap().agrees(contender); }
    if guard.is_some() {
        proof { head.preserve_seen(before, view@, published@.0.element().0); }
        let (_value, _observation, Tracked(authority), _, _) =
            take(head, Tracked(Some(view)), Ghost(Some(published@.0.element().0)), head.begin());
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
) -> ((next, observation, events, released, failure): StopRecheck<'a, S>)
    requires
        head.wf(), slot.wf(),
        guard.cell() == slot, guard.active(), guard.custody_matches(),
        slot.valid(*guard.payload_value()),
        slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::standalone())),
    ensures
        observation@.instance_id() == head.history_id(),
        slot.witnesses_release(released@, events@.0),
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
    let (Ghost(unlock), Ghost(fence), Tracked(releaser), _view, released) = guard.release_seq_cst_event(&mut order);
    let (empty, observation, Ghost(read), Tracked(reader)) =
        recheck(head, &mut order, Tracked(Some(_view.get())));
    proof { releaser.agrees(reader); }
    let events = Ghost((unlock, fence, read));
    if empty {
        return (None, observation, events, released, Tracked(None));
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
    (next, observation, events, released, Tracked(failure))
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
) -> ((next, observed, released, terminal): StopCut<'a, S>)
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
        released@.instance_id() == slot.proof_instance(),
        terminal@.is_some() ==> {
            let (sample, exchange) = terminal@.unwrap();
            &&& sample.instance_id() == slot.proof_instance()
            &&& sample.element().released == released@.element()
            &&& exchange.is_some() == (!sample.element().held && sample.element().tip == released@.element().stamp)
            &&& exchange.is_some() ==> {
                let step = exchange.unwrap();
                &&& step.instance_id() == head.history_id()
                &&& step.element().source == published.element()
                &&& step.element().written.0 == published.element().0 + 1
                &&& step.element().written.0 <= observed@.element().0
            }
        },
{
    let (next, observed, Ghost(events), released, Tracked(retry)) = release_and_recheck(head, slot, guard);
    let tracked terminal;
    proof {
        slot.release_witness_identity(released@, events.0);
        slot.failure_witness_identity(failed.1, failed.0@);
        terminal = if next.is_none() {
            if retry.is_some() {
                let tracked failure = retry.tracked_borrow();
                slot.failure_witness_identity(failure.1, failure.0@);
            }
            let tracked retry = if retry.is_some() { Some(retry.tracked_borrow()) } else { None };
            let tracked sample = super::handoff::capture_claim(slot, credits.1, released.borrow(), failed, retry);
            let tracked exchange = super::handoff::stopped_at_final_release(
                head, slot, credits.0, published, publication, failed,
                released.borrow(), &sample, events, observed.borrow(), retry,
            );
            Some((sample, exchange))
        } else {
            None
        };
    }
    (next, observed, released, Tracked(terminal))
}

} // verus!
