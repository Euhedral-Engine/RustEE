// verus: proven
//! Binds the claim token to the Rust guard and consumes it through the native release.

use super::flag::ClaimFlag;
use super::{ClaimCell, ClaimGuard, ClaimPayload, IsThread};
use core::marker::PhantomData;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder, fence_sc};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

impl<T> ClaimCell<T> {
    pub closed spec fn wf(&self) -> bool {
        self.claimed.wf()
    }

    pub closed spec fn namespace(&self) -> int {
        self.claimed.namespace()
    }

    pub(in crate::sync) closed spec fn location(&self) -> vstd::cell::CellId {
        self.claimed.loc()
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

    pub(super) const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures cell.wf(), cell.namespace() == namespace,
    {
        Self {
            claimed: ClaimFlag::new(Ghost(namespace)),
            value: ClaimPayload::new(value),
        }
    }

    #[inline]
    pub(in crate::sync) fn try_claim_event<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((guard, attempt, thread): (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            guard.is_some() ==> {
                &&& guard.unwrap().cell() == self
                &&& guard.unwrap().active()
                &&& guard.unwrap().ready(final(view)@)
                &&& guard.unwrap().claim_view().contains(final(view)@)
                &&& self.timestamp(old(view)@).is_some()
                    ==> self.timestamp(old(view)@).unwrap() < guard.unwrap().claim_timestamp()
            },
            final(view)@.contains(old(view)@),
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
        let (claimed, token, attempt, thread) = self.claimed.claim(order, Tracked(view));
        if claimed {
            (Some(ClaimGuard { cell: self, marker: PhantomData, token }), attempt, thread)
        } else {
            (None, attempt, thread)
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
        &&& self.cell.claimed.owns(self.token@.unwrap())
    }

    pub(in crate::sync) closed spec fn claim_timestamp(&self) -> nat {
        self.token@.unwrap().value().0
    }

    pub(in crate::sync) closed spec fn claim_view(&self) -> ThreadView {
        self.token@.unwrap().value().1
    }

    pub(in crate::sync) closed spec fn ready(&self, view: ThreadView) -> bool {
        &&& self.cell.claimed.timestamp(view).is_some()
        &&& self.token@.unwrap().value().0 <= self.cell.claimed.timestamp(view).unwrap()
        &&& view.contains(self.token@.unwrap().value().1)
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
                    && old(self).token@.unwrap().value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(view@@).is_some()
                    && timestamp <= old(self).cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let Tracked(mut view) = self.use_view();
        let tracked held = self.token.borrow_mut().tracked_take();
        let (unlock, thread) = self.cell.claimed.release(order, Tracked(&mut view), Tracked(held));
        (unlock, thread, Tracked(view))
    }

    #[inline]
    pub(in crate::sync) fn release_seq_cst_event(mut self, order: &mut LocalOrder)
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
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let (unlock, _releasing, Tracked(mut view)) = self.release_inner(order);
        let ghost released_at = view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut view));
        proof {
            _releasing.get().agrees(_fencing.get());
            self.cell.claimed.timestamp_monotone(released_at, view@);
        }
        self.finish_release();
        (unlock, barrier, _fencing, Tracked(view))
    }


}

} // verus!
