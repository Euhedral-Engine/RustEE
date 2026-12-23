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
use crate::atomic_weak::{group_view_history, store_release};
#[cfg(verus_keep_ghost)]
use crate::thread_view::ThreadView;

verus! {

broadcast use group_view_history;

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
