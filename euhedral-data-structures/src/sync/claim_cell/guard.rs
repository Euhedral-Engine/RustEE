// verus: proven
//! Binds the claim token to the Rust guard and consumes it through the native release.

use super::flag::ClaimFlag;
#[cfg(verus_keep_ghost)]
use super::ownership::{ReleaseData, release_still_in_history};
use super::{ClaimCell, ClaimGuard, ClaimPayload, FailedRead, IsThread, ReleaseOwner, ReleasedMessage};
use core::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder, fence_sc};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

type ClaimAttempt<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>, Tracked<Option<FailedRead>>);
type FencedRelease = (Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>);

impl<T> ClaimCell<T> {
    pub closed spec fn wf(&self) -> bool {
        self.claimed.wf() && self.claimed.payload() == self.value.id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.claimed.namespace()
    }

    pub(in crate::sync) closed spec fn location(&self) -> vstd::cell::CellId {
        self.claimed.loc()
    }

    pub(in crate::sync) closed spec fn witnesses_failure(&self, witness: FailedRead, attempt: Event) -> bool {
        self.claimed.witnesses_failure(witness, attempt)
    }

    pub(in crate::sync) proof fn failed_source(&self, witness: FailedRead, attempt: Event)
        requires self.witnesses_failure(witness, attempt),
        ensures attempt.kind() == (EventKind::FailedCas { location: self.location(), source: witness.element() }),
    {
        self.claimed.failed_source(witness, attempt);
    }

    pub(in crate::sync) proof fn read_failed_source(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked witness: &FailedRead,
        attempt: Event,
    ) -> ((history, current): (AtomicHistory<bool>, (nat, bool)))
        requires
            self.wf(),
            self.witnesses_failure(*witness, attempt),
        ensures
            history.get_value(witness.element()) == Some(true),
            super::ownership::claim_history(history, current),
        opens_invariants [self.namespace()]
    {
        self.claimed.read_failed_source(credit, witness, attempt)
    }

    pub(in crate::sync) proof fn cut_with_attempts(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked firing: Option<&FailedRead>,
        firing_claim: Event,
        tracked retry: Option<&FailedRead>,
        retry_claim: Event,
        tracked release: Option<&ReleasedMessage>,
        release_write: Event,
        tracked first_release: Option<&ReleasedMessage>,
        first_write: Event,
    ) -> ((history, current, payload, last): (AtomicHistory<bool>, (nat, bool), Option<T>, Option<ReleaseData>))
        requires
            self.wf(),
            firing.is_some() ==> self.witnesses_failure(*firing.unwrap(), firing_claim),
            retry.is_some() ==> self.witnesses_failure(*retry.unwrap(), retry_claim),
            release.is_some() ==> self.witnesses_release(*release.unwrap(), release_write),
            first_release.is_some() ==> self.witnesses_release(*first_release.unwrap(), first_write),
        ensures
            firing.is_some() ==> history.get_value(firing.unwrap().element()) == Some(true),
            retry.is_some() ==> history.get_value(retry.unwrap().element()) == Some(true),
            release.is_some() ==> release_still_in_history(history, release.unwrap().element()),
            first_release.is_some() ==> {
                let data = first_release.unwrap().element();
                &&& release_still_in_history(history, data)
                &&& last.is_some() && current.0 == data.stamp ==> last.unwrap() == data
            },
            last.is_some() ==> {
                &&& current == (last.unwrap().stamp, false)
                &&& release_still_in_history(history, last.unwrap())
            },
            super::ownership::claim_history(history, current),
            super::ownership::ordered_messages(history),
            payload.is_some() == !current.1,
        opens_invariants [self.namespace()]
    {
        self.claimed.cut_with_attempts(credit, firing, firing_claim, retry, retry_claim, release, release_write, first_release, first_write)
    }

    pub(in crate::sync) closed spec fn witnesses_release(&self, message: ReleasedMessage, write: Event) -> bool {
        self.claimed.witnesses_release(message, write)
    }

    pub(in crate::sync) proof fn release_stamp(&self, message: ReleasedMessage, write: Event)
        requires self.witnesses_release(message, write),
        ensures write.kind() == (EventKind::Write { location: self.location(), timestamp: message.element().stamp, seq_cst: false }),
    {
        self.claimed.release_stamp(message, write);
    }

    pub(in crate::sync) closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.claimed.timestamp(view)
    }

    pub(in crate::sync) proof fn timestamp_monotone(
        &self,
        before: ThreadView,
        after: ThreadView,
    )
        requires
            after.contains(before),
            self.timestamp(before).is_some(),
        ensures
            self.timestamp(after).is_some(),
            self.timestamp(before).unwrap() <= self.timestamp(after).unwrap(),
    {
        self.claimed.timestamp_monotone(before, after);
    }

    #[allow(unused_mut, reason = "the constructor moves the erased permission into the flag")]
    pub(super) const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures cell.wf(), cell.namespace() == namespace,
    {
        let mut value = ClaimPayload::initialize(value);
        let tracked permission = value.initialized.borrow_mut().tracked_take();
        let claimed = ClaimFlag::new(Tracked(permission), Ghost(namespace));
        Self { claimed, value }
    }

    #[inline]
    pub(in crate::sync) fn try_claim_event<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((guard, attempt, thread, failed): ClaimAttempt<'a, T>)
        requires self.wf(),
        ensures
            guard.is_some() ==> {
                &&& guard.unwrap().cell() == self
                &&& guard.unwrap().active()
                &&& guard.unwrap().ready(final(view)@)
                &&& guard.unwrap().claim_view().contains(final(view)@)
                &&& attempt@.kind() == (EventKind::Write {
                    location: self.location(), timestamp: guard.unwrap().claim_timestamp(), seq_cst: true,
                })
                &&& self.timestamp(old(view)@).is_some()
                    ==> self.timestamp(old(view)@).unwrap() < guard.unwrap().claim_timestamp()
            },
            final(view)@.contains(old(view)@),
            guard.is_none() == failed@.is_some(),
            failed@.is_some() ==> self.witnesses_failure(failed@.unwrap(), attempt@),
            guard.is_none() ==> match attempt@.kind() {
                EventKind::FailedCas { location, .. } => location == self.location(),
                _ => false,
            },
            attempt@.occurred(),
            attempt@.execution() == execution(),
            attempt@.thread() == thread@@,
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (claimed, token, attempt, thread, failed) = self.claimed.claim(order, Tracked(view));
        if claimed {
            (Some(ClaimGuard { cell: self, marker: PhantomData, token }), attempt, thread, failed)
        } else {
            (None, attempt, thread, failed)
        }
    }
}

impl<T> ClaimGuard<'_, T> {
    pub(in crate::sync) closed spec fn cell(&self) -> &ClaimCell<T> {
        self.cell
    }

    pub(in crate::sync) closed spec fn active(&self) -> bool {
        &&& self.cell.wf()
        &&& self.token@.is_some()
        &&& self.cell.claimed.owns(self.token@.unwrap().0)
        &&& self.token@.unwrap().1.id() == self.cell.value.id()
    }

    pub(in crate::sync) closed spec fn payload_value(&self) -> &T {
        self.token@.unwrap().1.value()
    }

    pub(in crate::sync) closed spec fn claim_timestamp(&self) -> nat {
        self.token@.unwrap().0.value().0
    }

    pub(in crate::sync) closed spec fn claim_view(&self) -> ThreadView {
        self.token@.unwrap().0.value().1
    }

    pub(in crate::sync) proof fn acquire_includes_release(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked message: &ReleasedMessage,
        write: Event,
    )
        requires
            self.active(),
            self.cell().witnesses_release(*message, write),
            message.element().stamp < self.claim_timestamp(),
        ensures self.claim_view().contains(message.element().view),
        opens_invariants [self.cell().namespace()]
    {
        let tracked (ref held, _) = *self.token.borrow().tracked_borrow();
        self.cell.claimed.acquire_includes_release(credit, held, message, write);
    }

    pub(in crate::sync) open spec fn ready(&self, view: ThreadView) -> bool {
        &&& self.cell().timestamp(view).is_some()
        &&& self.claim_timestamp() <= self.cell().timestamp(view).unwrap()
        &&& view.contains(self.claim_view())
    }

    #[inline]
    pub(super) fn borrow_payload(&self) -> (value: &T)
        requires self.active(),
        ensures *value == *self.token@.unwrap().1.value(),
        opens_invariants none
        no_unwind
    {
        let view = self.use_view();
        let tracked held = self.token.borrow().tracked_borrow();
        self.cell.value.borrow(Tracked(held), view)
    }

    #[inline]
    pub(super) fn borrow_payload_mut(&mut self) -> (value: &mut T)
        requires old(self).active(),
        ensures
            final(self).active(),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).token@.unwrap().1.value(),
            *final(value) == *final(self).token@.unwrap().1.value(),
        opens_invariants none
        no_unwind
    {
        let view = self.use_view();
        self.borrow_payload_mut_with_view(view)
    }

    #[inline]
    pub(in crate::sync) fn borrow_payload_mut_with_view(
        &mut self,
        Tracked(view): Tracked<ViewSeen>,
    ) -> (value: &mut T)
        requires old(self).active(), old(self).ready(view@),
        ensures
            final(self).active(),
            final(self).ready(view@),
            final(self).cell() == old(self).cell(),
            final(self).claim_timestamp() == old(self).claim_timestamp(),
            final(self).claim_view() == old(self).claim_view(),
            *value == *old(self).payload_value(),
            *final(value) == *final(self).payload_value(),
        opens_invariants none
        no_unwind
    {
        let tracked held = self.token.borrow_mut().tracked_borrow_mut();
        self.cell.value.borrow_mut(Tracked(held), Tracked(view))
    }

    #[inline]
    pub(super) fn release_inner(&mut self, order: &mut LocalOrder)
        -> ((unlock, thread, view): (Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>))
        requires old(self).active(),
        ensures
            final(self).token@.is_none(),
            final(self).cell() == old(self).cell(),
            unlock@.occurred(),
            unlock@.execution() == execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == old(self).cell().claimed.loc()
                    && old(self).token@.unwrap().0.value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(view@@).is_some()
                    && timestamp <= old(self).cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let Tracked(mut view) = self.use_view();
        let (unlock, thread, _) = self.release_inner_with_view(order, Tracked(&mut view), Ghost(ReleaseOwner::standalone()));
        (unlock, thread, Tracked(view))
    }

    #[inline]
    fn release_inner_with_view(
        &mut self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
    ) -> ((unlock, thread, message): (Ghost<Event>, Tracked<IsThread>, Tracked<ReleasedMessage>))
        requires old(self).active(), old(self).ready(old(view)@),
        ensures
            final(self).token@.is_none(),
            final(view)@.contains(old(view)@),
            old(self).cell().witnesses_release(message@, unlock@),
            old(self).claim_timestamp() < message@.element().stamp,
            message@.element().owner == owner,
            message@.element().acquired == (old(self).claim_timestamp(), old(self).claim_view()),
            message@.element().view == final(view)@,
            final(self).cell() == old(self).cell(),
            unlock@.occurred(),
            unlock@.execution() == execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == old(self).cell().claimed.loc()
                    && old(self).token@.unwrap().0.value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(final(view)@).is_some()
                    && timestamp <= old(self).cell().timestamp(final(view)@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let tracked (held, payload) = self.token.borrow_mut().tracked_take();
        self.cell.claimed.release(order, Tracked(view), Tracked(held), Tracked(payload), Ghost(owner))
    }

    #[inline]
    pub(in crate::sync) fn release_with_view(
        mut self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
    ) -> ((write, message): (Ghost<Event>, Tracked<ReleasedMessage>))
        requires self.active(), self.ready(view@),
        ensures
            self.cell().witnesses_release(message@, write@),
            self.claim_timestamp() < message@.element().stamp,
            message@.element().owner == owner,
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            message@.element().view.contains(view@),
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        let tracked mut view = view;
        let (write, _, message) = self.release_inner_with_view(order, Tracked(&mut view), Ghost(owner));
        self.finish_release();
        (write, message)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_event(self, order: &mut LocalOrder)
        -> ((unlock, fence, thread, view): (
            Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>,
        ))
        requires self.active(),
        ensures
            unlock@.occurred(),
            fence@.occurred(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == execution(),
            fence@.kind() == EventKind::Fence,
            fence@.thread() == thread@@,
            final(order).last() == Some(fence@),
            sequenced_before(unlock@, fence@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(view@@).is_some()
                    && timestamp <= self.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        let view = self.use_view();
        let (unlock, fence, thread, view, _) = self.release_seq_cst_with_view(order, view, Ghost(ReleaseOwner::standalone()));
        (unlock, fence, thread, view)
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_with_view(
        mut self,
        order: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        Ghost(owner): Ghost<ReleaseOwner>,
    )
        -> ((unlock, fence, thread, view, message): FencedRelease)
        requires self.active(), self.ready(initial_view@),
        ensures
            view@@.contains(initial_view@),
            self.cell().witnesses_release(message@, unlock@),
            message@.element().owner == owner,
            message@.element().acquired == (self.claim_timestamp(), self.claim_view()),
            unlock@.occurred(),
            fence@.occurred(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == execution(),
            fence@.kind() == EventKind::Fence,
            fence@.thread() == thread@@,
            final(order).last() == Some(fence@),
            sequenced_before(unlock@, fence@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(view@@).is_some()
                    && timestamp <= self.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let tracked mut current_view = initial_view;
        let (unlock, _releasing, message) = self.release_inner_with_view(order, Tracked(&mut current_view), Ghost(owner));
        let ghost released_at = current_view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut current_view));
        proof {
            _releasing.get().agrees(_fencing.get());
            self.cell.claimed.timestamp_monotone(released_at, current_view@);
        }
        self.finish_release();
        (unlock, barrier, _fencing, Tracked(current_view), message)
    }


}

} // verus!
