// verus: proven
//! Tracked state transitions for an atomic compact pointer publication.

#[cfg(verus_keep_ghost)]
use crate::atomic_weak::{AtomicPointsTo, PeekPublication, store_release};
use crate::thread_view::{Objective, ThreadView};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

pub type PointerWrite = (CellId, *mut u8, ThreadView);

/// Tracked transitions around the actual Release of a compact pointer word.
pub trait PeekWriteTransition<K, S: Objective, P: InvariantPredicate<K, S>>: Sized {
    type Pending;
    type Completed;

    spec fn ready(self, key: K, write: PointerWrite) -> bool;
    spec fn holds_point(
        self, key: K, write: PointerWrite, point: AtomicPointsTo<*mut u8>, pending: Self::Pending,
    ) -> bool;
    spec fn completed(
        self, key: K, write: PointerWrite, publication: PeekPublication, result: Self::Completed, after: ThreadView,
    ) -> bool;

    proof fn prepare(tracked self, key: K, write: PointerWrite, tracked state: S)
        -> (tracked out: (AtomicPointsTo<*mut u8>, Self::Pending))
        requires self.ready(key, write), P::inv(key, state),
        ensures out.0.loc() == write.0, self.holds_point(key, write, out.0, out.1);

    proof fn finish(
        request: Self, key: K, write: PointerWrite, prior: AtomicPointsTo<*mut u8>, after: ThreadView,
        tracked point: AtomicPointsTo<*mut u8>, tracked publication: PeekPublication, tracked pending: Self::Pending,
    ) -> (tracked out: (S, Self::Completed))
        requires
            request.ready(key, write), request.holds_point(key, write, prior, pending),
            publication.recorded_by(point), publication.value() == write.1,
            store_release(prior, point, write.2, after, write.1, publication.timestamp(), publication.message_view()),
        ensures P::inv(key, out.0), request.completed(key, write, publication, out.1, after);
}

} // verus!
