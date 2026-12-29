// verus: proven
//! Publication evidence for borrowing the compact pointer word.

use super::PAtomicWeakPtr;
use crate::atomic_weak::{AtomicPointsTo, StoreData};
use crate::invariant::ObjectiveInvariant;
use crate::invariant::pointer_publication::PeekWriteTransition;
use crate::thread_view::{Objective, ViewSeen};
use core::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::atomic_weak::{group_view_history, store_insert_history, store_relaxed, store_release};
#[cfg(verus_keep_ghost)]
use crate::thread_view::ThreadView;

verus! {

broadcast use group_view_history;

impl<V> AtomicPointsTo<V> {
    /// Initialization creates the only message in a fresh history. Stores
    /// and updates extend that history without replacing earlier writers.
    pub closed spec fn writer_view(&self, t: nat) -> ThreadView {
        if self.hist().is_singleton(t, self.hist().index(t)) {
            self.hist().thread_view(t)
        } else {
            self.post_write_view(t)
        }
    }

    pub closed spec fn retains_writers(&self, next: Self) -> bool {
        forall |t: nat| self.hist().contains_timestamp(t)
            ==> #[trigger] next.writer_view(t) == self.writer_view(t)
    }

    pub proof fn retained_writer(&self, next: Self, t: nat)
        requires self.retains_writers(next), self.hist().contains_timestamp(t),
        ensures next.writer_view(t) == self.writer_view(t),
    {
    }

    /// A plain borrow must follow the writers of all earlier entries.
    /// A relaxed write can publish a smaller view than its writer had.
    pub closed spec fn covers_writes(&self, through: nat, seen: ThreadView) -> bool {
        forall |t: nat| #[trigger] self.hist().contains_timestamp(t) && t <= through
            ==> seen.contains(self.hist().thread_view(t)) && seen.contains(self.writer_view(t))
    }

    pub proof fn covered_message(&self, through: nat, seen: ThreadView, t: nat)
        requires self.covers_writes(through, seen), self.hist().contains_timestamp(t), t <= through,
        ensures seen.contains(self.hist().thread_view(t)), seen.contains(self.writer_view(t)),
    {
    }

    pub proof fn covers_initial(&self, first: nat, value: V, initial: ThreadView, seen: ThreadView)
        requires self.hist().is_singleton(first, (value, initial)), seen.contains(initial),
        ensures self.covers_writes(first, seen),
    {
    }

    pub proof fn covers_later(&self, through: nat, before: ThreadView, after: ThreadView)
        requires self.covers_writes(through, before), after.contains(before),
        ensures self.covers_writes(through, after),
    {
        assert forall |t: nat| #[trigger] self.hist().contains_timestamp(t) && t <= through
            implies after.contains(self.hist().thread_view(t)) && after.contains(self.writer_view(t)) by {
            ThreadView::contains_trans(after, before, self.writer_view(t));
            ThreadView::contains_trans(after, before, self.hist().thread_view(t));
        }
    }

    /// Inserting a later publication preserves the view needed for the earlier vacancy.
    pub proof fn preserves_prefix(
        &self, next: Self, through: nat, floor: ThreadView, value: V, write: nat, message: ThreadView,
    )
        requires
            self.covers_writes(through, floor), through < write,
            store_insert_history(*self, next, value, write, message),
        ensures next.covers_writes(through, floor),
    {
        assert forall |t: nat| #[trigger] next.hist().contains_timestamp(t) && t <= through
            implies floor.contains(next.hist().thread_view(t)) && floor.contains(next.writer_view(t)) by {
            assert(self.hist().contains_timestamp(t));
            assert(self.hist().get(t) == next.hist().get(t));
            assert(self.writer_view(t) == next.writer_view(t));
        }
    }

    /// The view includes an older prefix and the only following message.
    pub proof fn covers_next(
        &self, through: nat, floor: ThreadView, write: nat, seen: ThreadView,
    )
        requires
            self.covers_writes(through, floor), seen.contains(floor),
            through < write, self.hist().contains_timestamp(write),
            seen.contains(self.hist().thread_view(write)), seen.contains(self.writer_view(write)),
            forall |t: nat| #[trigger] self.hist().contains_timestamp(t) && through < t <= write ==> t == write,
        ensures self.covers_writes(write, seen),
    {
        self.covers_later(through, floor, seen);
    }

    /// The consumer observes the previous vacancy and acquires the one following release.
    pub proof fn covers_publication(
        &self, next: Self, empty: nat, floor: ThreadView, value: V, write: nat, message: ThreadView,
        seen: ThreadView,
    )
        requires
            self.hist().is_max_timestamp(empty), self.covers_writes(empty, floor),
            empty < write, store_insert_history(*self, next, value, write, message),
            next.writer_view(write) == message,
            seen.contains(floor), seen.contains(message),
        ensures next.covers_writes(write, seen),
    {
        self.preserves_prefix(next, empty, floor, value, write, message);
        assert forall |t: nat| #[trigger] next.hist().contains_timestamp(t) && empty < t <= write
            implies t == write by {
            if t != write {
                assert(self.hist().contains_timestamp(t));
            }
        }
        next.covers_next(empty, floor, write, seen);
    }

    /// The consumer keeps the whole view after the clear, including the preceding publication.
    pub proof fn covers_retirement(
        &self, next: Self, full: nat, before: ThreadView, after: ThreadView,
        vacancy: V, clear: nat, message: ThreadView,
    )
        requires
            self.hist().is_max_timestamp(full), self.covers_writes(full, before),
            store_relaxed(*self, next, before, after, vacancy, clear, message),
            full < clear,
        ensures next.covers_writes(clear, after),
    {
        self.preserves_prefix(next, full, before, vacancy, clear, message);
        ThreadView::contains_strict_contains(after, before);
        assert forall |t: nat| #[trigger] next.hist().contains_timestamp(t) && full < t <= clear
            implies t == clear by {
            if t != clear {
                assert(self.hist().contains_timestamp(t));
            }
        }
        next.covers_next(full, before, clear, after);
    }
}

pub tracked struct PeekPublication {
    ghost location: CellId,
    ghost value: *mut u8,
    ghost release: StoreData,
}

impl PeekPublication {
    pub closed spec fn value(&self) -> *mut u8 { self.value }

    pub closed spec fn receipt(&self) -> StoreData { self.release }

    pub open spec fn timestamp(&self) -> nat { self.receipt().timestamp }

    pub open spec fn message_view(&self) -> ThreadView { self.receipt().message_view }

    pub closed spec fn recorded_by(&self, point: AtomicPointsTo<*mut u8>) -> bool {
        &&& self.location == point.loc()
        &&& self.release.order == Ordering::Release
        &&& point.hist().get(self.timestamp()) == Some((self.value(), self.message_view()))
    }

    /// Only the release metadata is copyable. Payload custody is held separately.
    pub proof fn from_metadata(metadata: Ghost<Self>) -> (tracked receipt: Self)
        ensures receipt == metadata@,
    {
        let ghost recorded = metadata@;
        PeekPublication { location: recorded.location, value: recorded.value, release: recorded.release }
    }

    pub proof fn recorded_message(tracked &self, point: AtomicPointsTo<*mut u8>)
        requires self.recorded_by(point)
        ensures
            point.hist().get(self.timestamp()) == Some((self.value(), self.message_view())),
            self.receipt().order == Ordering::Release,
            self.receipt().timestamp == self.timestamp(),
            self.receipt().message_view == self.message_view(),
    {
    }
}

} // verus!

verus! {

impl PAtomicWeakPtr<u8> {
    #[verifier::atomic]
    #[inline(always)]
    pub fn store_for_peek(
        &self, value: *mut u8, Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (publication: Tracked<PeekPublication>)
        requires self.loc() == old(point).loc(),
        ensures
            publication@.recorded_by(*final(point)),
            publication@.value() == value,
            store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                publication@.timestamp(), publication@.message_view()),
        opens_invariants none
        no_unwind
    {
        let Ghost(release) = self.store(value, Ordering::Release, Tracked(view), Tracked(point));
        proof {
            assert(point.hist().contains_timestamp(release.timestamp));
        }
        Tracked(PeekPublication { location: self.loc(), value, release })
    }
}

}

verus! {

impl PAtomicWeakPtr<u8> {
    /// Keeps the permission inside one atomic opening and seals the receipt of the real Release.
    #[inline(always)]
    pub fn store_for_peek_in<K, S: Objective, P: InvariantPredicate<K, S>, R: PeekWriteTransition<K, S, P>>(
        &self, value: *mut u8, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(invariant): Tracked<&ObjectiveInvariant<K, S, P>>, Tracked(request): Tracked<R>,
    ) -> (out: (Tracked<R::Completed>, Ghost<PeekPublication>))
        requires request.ready(invariant.constant(), (self.loc(), value, old(view)@)),
        ensures
            request.completed(invariant.constant(), (self.loc(), value, old(view)@), out.1@, out.0@, final(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    {
        let tracked completed;
        let ghost receipt;
        open_atomic_invariant!(invariant.inner() => state => {
            let ghost key = invariant.constant();
            let ghost write = (self.loc(), value, view@);
            let ghost original = request;
            let tracked (mut point, pending) = request.prepare(key, write, state);
            let ghost prior = point;
            let Ghost(release) = self.store(value, Ordering::Release, Tracked(view), Tracked(&mut point));
            proof {
                let tracked publication = PeekPublication { location: self.loc(), value, release };
                assert(point.hist().contains_timestamp(release.timestamp));
                receipt = publication;
                let tracked (restored, output) = R::finish(original, key, write, prior, view@, point, publication, pending);
                state = restored;
                completed = output;
            }
        });
        (Tracked(completed), Ghost(receipt))
    }
}

} // verus!
