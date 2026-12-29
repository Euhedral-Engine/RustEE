// verus: proven
//! Transfers each boxed value to the slot, the caller, or its destructor.

#[cfg(verus_keep_ghost)]
use super::head::Action;
use super::types::{Observation, ValueAuth, ValueWitness};
use super::{
    boxes,
    boxes::Disposal,
    head::{Completed, Cursor, DropReady, Head, Ticket},
};
use core::ptr;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::thread::IsThread;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, records};

verus! {

pub type Published<T> = (Observation, ValueWitness<T>);
pub type Retired<T> = (Tracked<Observation>, Tracked<Option<Disposal<T>>>);
pub type Publication<T> = (
    Tracked<Published<T>>, Retired<T>, Ghost<Option<Event>>, Tracked<Option<IsThread>>, Tracked<ViewSeen>, Tracked<Completed>,
);
pub(super) type Taken<T> = (Option<T>, Tracked<Observation>, Tracked<Option<ValueAuth<T>>>, Tracked<ViewSeen>, Tracked<Completed>);
pub type Recheck = (bool, Tracked<Observation>, Ghost<Event>, Tracked<IsThread>);

#[inline]
pub(super) fn replace<T, const SC: bool>(
    head: &Head<T>, value: T, order: &mut LocalOrder, ticket: Tracked<Ticket>,
    Tracked(cursor): Tracked<&mut Option<Cursor>>,
) -> ((published, retired, event, thread, seen, completed): Publication<T>)
    requires head.wf(), ticket@.owner() == head.history_id(), head.accepts(*old(cursor)),
    ensures
        head.accepts(*final(cursor)), final(cursor).is_some() == old(cursor).is_some(),
        old(cursor).is_some() ==> {
            &&& retired.0@.element() == old(cursor).unwrap()@.unwrap()
            &&& final(cursor).unwrap()@ == Some(published@.0.element())
        },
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
    opens_invariants any
{
    let ghost contents = value;
    let (raw, Tracked(live), Tracked(mut view)) = boxes::allocate(value);
    let tracked (authority, witness) = ValueAuth::new(Ghost(contents));
    proof { euhedral_weak_memory::thread_view::ThreadView::contains_refl(view@); }
    let (old, Tracked(removed), Tracked(previous), Tracked(written), event, thread, completed) =
        head.swap::<SC>(raw, Tracked(Some((live, authority))), order, Tracked(&mut view), Ghost(None), ticket, Tracked(&mut *cursor));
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
    Tracked(cursor): Tracked<&mut Option<Cursor>>,
) -> ((value, source, removed, seen, completed): Taken<T>)
    requires
        head.wf(),
        _ticket@.owner() == head.history_id(),
        head.accepts(*old(cursor)),
        floor.is_some() ==> prior.is_some() && head.sees(prior.unwrap()@, floor.unwrap()),
    ensures
        source@.instance_id() == head.history_id(),
        head.accepts(*final(cursor)), final(cursor).is_some() == old(cursor).is_some(),
        old(cursor).is_some() && prior.is_some() && head.sees(prior.unwrap()@, old(cursor).unwrap()@.unwrap().0) ==> {
            &&& source@.element() == old(cursor).unwrap()@.unwrap()
            &&& final(cursor).unwrap()@ == Some((
                if value.is_some() { source@.element().0 + 1 } else { source@.element().0 }, None,
            ))
            &&& head.sees(seen@@, final(cursor).unwrap()@.unwrap().0)
            &&& value.is_none() ==> completed@.action() == Action::EmptyRead(source@.element().0)
        },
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
    opens_invariants any
{
    let mut order = LocalOrder::begin();
    let tracked mut view = if prior.is_some() { prior.tracked_unwrap() } else { ViewSeen::new() };
    let tracked known = if cursor.is_some() { Some(cursor.tracked_borrow()) } else { None };
    let (found, Tracked(read), _, _, Tracked(done), Tracked(pending)) =
        head.read::<false>(&mut order, Tracked(&mut view), Ghost(floor), Tracked(Some(_ticket.get())), Tracked(known));
    if found.addr() == 0 {
        return (None, Tracked(read), Tracked(None), Tracked(view), Tracked(done.tracked_unwrap()));
    }
    let (raw, Tracked(removed), Tracked(previous), _, _, _, completed) =
        head.swap::<false>(ptr::null_mut(), Tracked(None), &mut order, Tracked(&mut view),
            Ghost(Some(read.element().0)), Tracked(pending.tracked_unwrap()), Tracked(&mut *cursor));
    if raw.addr() == 0 {
        return (None, Tracked(previous), Tracked(None), Tracked(view), completed);
    }
    let tracked (lease, authority) = removed.tracked_unwrap();
    // SAFETY: the swap returned this pointer with its exclusive lease and acquired view.
    let value = *unsafe { boxes::into_box(raw, Tracked(lease), Tracked(view)) };
    (Some(value), Tracked(previous), Tracked(Some(authority)), Tracked(view), completed)
}

#[inline]
pub(super) fn recheck<T>(head: &Head<T>, order: &mut LocalOrder, _prior: Tracked<Option<ViewSeen>>, known: Tracked<Option<&Cursor>>)
    -> ((empty, read, event, thread): Recheck)
    requires head.wf(), known@.is_some() ==> head.accepts(Some(*known@.unwrap())),
    ensures
        known@.is_some() && _prior@.is_some() && head.sees(_prior@.unwrap()@, known@.unwrap()@.unwrap().0)
            ==> read@.element() == known@.unwrap()@.unwrap(),
        read@.instance_id() == head.history_id(),
        empty == read@.element().1.is_none(),
        records(*old(order), *final(order), thread@, event@),
        event@.kind() == (EventKind::Load { location: head.loc(), source: read@.element().0 }),
    opens_invariants [head.namespace()]
    no_unwind
{
    let tracked mut view = if _prior@.is_some() { _prior.get().tracked_unwrap() } else { ViewSeen::new() };
    let (value, read, Ghost(event), Tracked(thread), _, _) =
        head.read::<true>(order, Tracked(&mut view), Ghost(None), Tracked(None), known);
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
    opens_invariants any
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

} // verus!
