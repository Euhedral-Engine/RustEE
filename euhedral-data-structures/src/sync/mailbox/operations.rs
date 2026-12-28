// verus: proven
//! Verified public operations and ordered event wrappers for `Mailbox`.

use super::Mailbox;
#[cfg(verus_keep_ghost)]
use super::boxes::Disposal;
#[cfg(verus_keep_ghost)]
use super::checked::Published;
use super::checked::{self, Publication, Recheck, Taken};
#[cfg(verus_keep_ghost)]
use super::head::{Action, Completed, Cursor};
use super::head::{Head, Ticket};
#[cfg(verus_keep_ghost)]
use super::types::{ExchangeStep, Observation, ValueAuth};
use core::marker::PhantomData;
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{Event, EventKind, execution, records};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::thread::IsThread;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

impl<T> Mailbox<T> {
    pub closed spec fn wf(&self) -> bool {
        self.head.wf()
    }

    pub closed spec fn initial(&self) -> bool { self.head.initial() }

    pub closed spec fn shared(&self) -> bool { self.head.shared() }

    pub closed spec fn accepts(&self, cursor: Option<Cursor>) -> bool { self.head.accepts(cursor) }

    /// Recovers the current empty write and the right to follow later writes.
    pub proof fn take_initial(tracked &mut self) -> (tracked start: (ViewSeen, Cursor))
        requires old(self).wf(), old(self).initial(),
        ensures
            final(self).wf(), !final(self).initial(),
            final(self).history_id() == old(self).history_id(),
            final(self).loc() == old(self).loc(), final(self).namespace() == old(self).namespace(),
            final(self).accepts(Some(start.1)), start.1@.is_some(), start.1@.unwrap().1.is_none(),
            final(self).sees(start.0@, start.1@.unwrap().0),
    {
        self.head.take_initial()
    }

    /// Releases the exact current-slot witness before allowing concurrent replacements.
    pub proof fn share(tracked &mut self, tracked credit: OpenInvariantCredit, tracked cursor: Cursor)
        requires old(self).wf(), old(self).accepts(Some(cursor)),
        ensures
            final(self).wf(), final(self).shared(),
            final(self).accepts(None),
            final(self).history_id() == old(self).history_id(),
            final(self).loc() == old(self).loc(), final(self).namespace() == old(self).namespace(),
        opens_invariants [old(self).namespace()]
    {
        self.head.share(credit, cursor);
    }

    pub closed spec fn loc(&self) -> CellId {
        self.head.loc()
    }

    pub closed spec fn history_id(&self) -> InstanceId {
        self.head.history_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.head.namespace()
    }

    pub closed spec fn sees(&self, view: ThreadView, stamp: nat) -> bool {
        self.head.sees(view, stamp)
    }

    pub proof fn preserve_seen(&self, before: ThreadView, after: ThreadView, stamp: nat)
        requires after.contains(before), self.sees(before, stamp),
        ensures self.sees(after, stamp),
    {
        self.head.preserve_seen(before, after, stamp);
    }

    pub proof fn same_write(tracked &self, tracked a: &Observation, tracked b: &Observation)
        requires a.instance_id() == self.history_id(), b.instance_id() == self.history_id(),
        ensures a.element().0 == b.element().0 ==> a.element().1 == b.element().1,
    {
        self.head.same_write(a, b);
    }

    pub proof fn successor(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked earlier: &Observation,
        tracked later: &Observation,
    ) -> (tracked step: ExchangeStep)
        requires
            self.wf(),
            earlier.instance_id() == self.history_id(),
            later.instance_id() == self.history_id(),
            earlier.element().0 < later.element().0,
        ensures
            step.instance_id() == self.history_id(),
            step.element().source == earlier.element(),
            step.element().written.0 == earlier.element().0 + 1,
            step.element().written.0 <= later.element().0,
        opens_invariants [self.namespace()]
    {
        self.head.successor(credit, earlier, later)
    }

    #[inline(always)]
    pub fn begin(&self) -> (ticket: Tracked<Ticket>)
        requires self.wf(),
        ensures ticket@.owner() == self.history_id(),
        opens_invariants none
        no_unwind
    {
        self.head.begin()
    }

    #[doc(hidden)]
    #[inline]
    pub fn replace_seq_cst_event(
        &self,
        value: T,
        order: &mut LocalOrder,
    ) -> ((published, retired, event, thread, seen, completed): Publication<T>)
        requires self.wf(), self.shared(),
        ensures
            completed@.ticket().owner() == self.history_id(),
            completed@.action() == (Action::Swap { source: retired.0@.element(), written: published@.0.element() }),
            published@.0.instance_id() == self.history_id(),
            published@.0.element().1 == Some(published@.1.id()),
            published@.1@@ == value,
            self.sees(seen@@, published@.0.element().0),
            retired.0@.instance_id() == self.history_id(),
            published@.0.element().0 == retired.0@.element().0 + 1,
            retired.0@.element().1 == if retired.1@.is_some() { Some(retired.1@.unwrap().id()) } else { None },
            event@.is_some(),
            thread@.is_some(),
            records(*old(order), *final(order), thread@.unwrap(), event@.unwrap()),
            event@.unwrap().kind() == (EventKind::Write {
                location: self.loc(), timestamp: published@.0.element().0, seq_cst: true,
            }),
        opens_invariants any
    {
        let ticket = self.head.begin();
        let tracked mut cursor = None;
        checked::replace::<T, true>(&self.head, value, order, ticket, Tracked(&mut cursor))
    }

    #[doc(hidden)]
    #[inline]
    pub fn is_empty_seq_cst_event(
        &self,
        order: &mut LocalOrder,
        prior: Tracked<Option<ViewSeen>>,
    ) -> ((empty, read, event, thread): Recheck)
        requires self.wf(),
        ensures
            read@.instance_id() == self.history_id(),
            empty == read@.element().1.is_none(),
            records(*old(order), *final(order), thread@, event@),
            event@.kind() == (EventKind::Load { location: self.loc(), source: read@.element().0 }),
        opens_invariants [self.namespace()]
        no_unwind
    {
        checked::recheck(&self.head, order, prior, Tracked(None))
    }
}

} // verus!

#[verus_verify]
impl<T> Mailbox<T> {
    /// An empty mailbox.
    #[verus_spec(mailbox =>
        with Ghost(namespace): Ghost<int>
            -> view: Tracked<ViewSeen>
        ensures
            mailbox.wf(), mailbox.initial(),
            mailbox.namespace() == namespace,
        opens_invariants none
        no_unwind
    )]
    pub const fn new() -> Self {
        #[allow(
            unused_mut,
            reason = "Verus assigns the caller namespace in proof mode"
        )]
        let mut ns = verus_exec_expr! { Ghost(0int) };
        proof! { *ns.borrow_mut() = namespace; }
        let (head, _view) = Head::new(ns);
        proof_with! { |= _view }
        Self {
            head,
            _marker: PhantomData,
        }
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `AcqRel` ordering.
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the publication receipts to the unit return"
    )]
    #[verus_spec(_ =>
        with Tracked(cursor): Tracked<&mut Option<Cursor>> -> outcome: Tracked<(Published<T>, (Observation, Option<Disposal<T>>), ViewSeen, Completed)>
        requires self.wf(), self.accepts(*old(cursor)),
        ensures
            self.accepts(*final(cursor)), final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& outcome@.1.0.element() == old(cursor).unwrap()@.unwrap()
                &&& final(cursor).unwrap()@ == Some(outcome@.0.0.element())
            },
            outcome@.3.ticket().owner() == self.history_id(),
            outcome@.3.action() == (Action::Swap { source: outcome@.1.0.element(), written: outcome@.0.0.element() }),
            outcome@.0.0.instance_id() == self.history_id(),
            outcome@.0.0.element().1 == Some(outcome@.0.1.id()),
            outcome@.0.1@@ == value,
            self.sees(outcome@.2@, outcome@.0.0.element().0),
            outcome@.1.0.instance_id() == self.history_id(),
            outcome@.0.0.element().0 == outcome@.1.0.element().0 + 1,
            outcome@.1.0.element().1 == if outcome@.1.1.is_some() { Some(outcome@.1.1.unwrap().id()) } else { None },
        opens_invariants any
    )]
    pub fn replace(&self, value: T) {
        let (_published, (_previous, _disposed), _, _, _seen, _completed) = verus_exec_expr! {
            checked::replace::<T, false>(
                &self.head, value, &mut LocalOrder::begin(), self.head.begin(), Tracked(cursor),
            )
        };
        proof_decl! {
            let tracked outcome = (
                _published.get(),
                (_previous.get(), _disposed.get()),
                _seen.get(),
                _completed.get(),
            );
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `SeqCst` ordering for
    /// Dekker pairing with a [`ClaimCell`](crate::sync::ClaimCell) release.
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the publication receipts to the unit return"
    )]
    #[verus_spec(_ =>
        with Tracked(cursor): Tracked<&mut Option<Cursor>> -> outcome: Tracked<(Published<T>, (Observation, Option<Disposal<T>>), Ghost<Event>, IsThread, ViewSeen, Completed)>
        requires self.wf(), self.accepts(*old(cursor)),
        ensures
            self.accepts(*final(cursor)), final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& outcome@.1.0.element() == old(cursor).unwrap()@.unwrap()
                &&& final(cursor).unwrap()@ == Some(outcome@.0.0.element())
            },
            outcome@.5.ticket().owner() == self.history_id(),
            outcome@.5.action() == (Action::Swap { source: outcome@.1.0.element(), written: outcome@.0.0.element() }),
            outcome@.0.0.instance_id() == self.history_id(),
            outcome@.0.0.element().1 == Some(outcome@.0.1.id()),
            outcome@.0.1@@ == value,
            self.sees(outcome@.4@, outcome@.0.0.element().0),
            outcome@.1.0.instance_id() == self.history_id(),
            outcome@.0.0.element().0 == outcome@.1.0.element().0 + 1,
            outcome@.1.0.element().1 == if outcome@.1.1.is_some() { Some(outcome@.1.1.unwrap().id()) } else { None },
            outcome@.2@.occurred(),
            outcome@.2@.execution() == execution(),
            outcome@.2@.thread() == outcome@.3@,
            outcome@.2@.kind() == (EventKind::Write {
                location: self.loc(), timestamp: outcome@.0.0.element().0, seq_cst: true,
            }),
        opens_invariants any
    )]
    pub fn replace_seq_cst(&self, value: T) {
        let (_published, (_previous, _disposed), _event, _thread, _seen, _completed) = verus_exec_expr! {
            checked::replace::<T, true>(
                &self.head, value, &mut LocalOrder::begin(), self.head.begin(), Tracked(cursor),
            )
        };
        proof_decl! {
            let tracked outcome = (
                _published.get(),
                (_previous.get(), _disposed.get()),
                Ghost(_event@.unwrap()),
                _thread.get().tracked_unwrap(),
                _seen.get(),
                _completed.get(),
            );
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }

    /// Takes the pending value if present. Allocates nothing and avoids an atomic read-modify-write
    /// when the slot is empty.
    #[verus_spec(value =>
        with Tracked(prior): Tracked<Option<ViewSeen>>, Ghost(floor): Ghost<Option<nat>>, Tracked(cursor): Tracked<&mut Option<Cursor>>
            -> outcome: Tracked<(Observation, Option<ValueAuth<T>>, ViewSeen, Completed)>
        requires
            self.wf(), self.accepts(*old(cursor)),
            floor.is_some() ==> prior.is_some() && self.sees(prior.unwrap()@, floor.unwrap()),
        ensures
            self.accepts(*final(cursor)), final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() && prior.is_some() && self.sees(prior.unwrap()@, old(cursor).unwrap()@.unwrap().0) ==> {
                &&& outcome@.0.element() == old(cursor).unwrap()@.unwrap()
                &&& final(cursor).unwrap()@ == Some((
                    if value.is_some() { outcome@.0.element().0 + 1 } else { outcome@.0.element().0 }, None,
                ))
                &&& self.sees(outcome@.2@, final(cursor).unwrap()@.unwrap().0)
                &&& value.is_none() ==> outcome@.3.action() == Action::EmptyRead(outcome@.0.element().0)
            },
            outcome@.0.instance_id() == self.history_id(),
            outcome@.3.ticket().owner() == self.history_id(),
            match outcome@.3.action() {
                Action::EmptyRead(stamp) => value.is_none() && outcome@.0.element() == (stamp, None),
                Action::Swap { source: predecessor, written } =>
                    outcome@.0.element() == predecessor && written.0 == predecessor.0 + 1 && written.1.is_none(),
            },
            outcome@.0.element().1.is_some() == value.is_some(),
            floor.is_some() ==> floor.unwrap() <= outcome@.0.element().0,
            self.sees(outcome@.2@, outcome@.0.element().0),
            value.is_some() == outcome@.1.is_some(),
            value.is_some() ==> {
                &&& outcome@.0.element().1 == Some(outcome@.1.unwrap().id())
                &&& value.unwrap() == outcome@.1.unwrap()@@
            },
        opens_invariants any
    )]
    pub fn take(&self) -> Option<T> {
        let (value, _source, _removed, _seen, _completed) = verus_exec_expr! {
            checked::take(&self.head, Tracked(prior), Ghost(floor), self.head.begin(), Tracked(cursor))
        };
        proof_decl! {
            let tracked outcome = (_source.get(), _removed.get(), _seen.get(), _completed.get());
        }
        proof_with! { |= Tracked(outcome) }
        value
    }

    #[inline]
    #[allow(dead_code, reason = "used by the stop protocol proof in Verus builds")]
    #[verus_spec((value, source, removed, seen, completed) =>
        requires
            self.wf(), self.shared(),
            _floor@.is_some() ==> _prior@.is_some() && self.sees(_prior@.unwrap()@, _floor@.unwrap()),
        ensures
            source@.instance_id() == self.history_id(),
            completed@.ticket().owner() == self.history_id(),
            match completed@.action() {
                Action::EmptyRead(stamp) => value.is_none() && source@.element() == (stamp, None),
                Action::Swap { source: predecessor, written } =>
                    source@.element() == predecessor && written.0 == predecessor.0 + 1 && written.1.is_none(),
            },
            source@.element().1.is_some() == value.is_some(),
            _floor@.is_some() ==> _floor@.unwrap() <= source@.element().0,
            self.sees(seen@@, source@.element().0),
            value.is_some() == removed@.is_some(),
            value.is_some() ==> {
                &&& source@.element().1 == Some(removed@.unwrap().id())
                &&& value.unwrap() == removed@.unwrap()@@
            },
        opens_invariants any
    )]
    pub(in crate::sync) fn take_observed(
        &self,
        _prior: Tracked<Option<ViewSeen>>,
        _floor: Ghost<Option<nat>>,
    ) -> Taken<T> {
        proof_decl! {
            let tracked outcome: (Observation, Option<ValueAuth<T>>, ViewSeen, Completed);
            let tracked mut cursor = None;
        }
        let value = {
            proof_with! { _prior, _floor, Tracked(&mut cursor) => Tracked(outcome) }
            self.take()
        };
        proof_decl! {
            let tracked (source, removed, seen, completed) = outcome;
        }
        (
            value,
            verus_exec_expr! { Tracked(source) },
            verus_exec_expr! { Tracked(removed) },
            verus_exec_expr! { Tracked(seen) },
            verus_exec_expr! { Tracked(completed) },
        )
    }

    /// Whether the slot is empty, observed with `SeqCst` ordering for Dekker re-checks.
    #[verus_spec(empty =>
        with Tracked(prior): Tracked<Option<ViewSeen>>, Tracked(known): Tracked<Option<&Cursor>>
            -> outcome: Tracked<(Observation, Ghost<Event>, IsThread)>
        requires self.wf(), known.is_some() ==> self.accepts(Some(*known.unwrap())),
        ensures
            known.is_some() && prior.is_some() && self.sees(prior.unwrap()@, known.unwrap()@.unwrap().0)
                ==> outcome@.0.element() == known.unwrap()@.unwrap(),
            outcome@.0.instance_id() == self.history_id(),
            empty == outcome@.0.element().1.is_none(),
            outcome@.1@.occurred(),
            outcome@.1@.execution() == execution(),
            outcome@.1@.thread() == outcome@.2@,
            outcome@.1@.kind() == (EventKind::Load {
                location: self.loc(), source: outcome@.0.element().0,
            }),
    )]
    pub fn is_empty_seq_cst(&self) -> bool {
        let (empty, _read, _event, _thread) = verus_exec_expr! {
            checked::recheck(&self.head, &mut LocalOrder::begin(), Tracked(prior), Tracked(known))
        };
        proof_decl! {
            let tracked outcome = (_read.get(), _event, _thread.get());
        }
        proof_with! { |= Tracked(outcome) }
        empty
    }
}

#[verus_verify]
impl<T> Default for Mailbox<T> {
    #[verus_spec(mailbox =>
        ensures
            mailbox.wf(), mailbox.initial(),
            mailbox.namespace() == 0,
    )]
    fn default() -> Self {
        proof_decl! {
            let tracked _view: ViewSeen;
        }
        proof_with! { Ghost(0) => Tracked(_view) }
        Self::new()
    }
}
