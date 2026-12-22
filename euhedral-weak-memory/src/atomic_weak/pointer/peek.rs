// verus: proven
//! Publication evidence for borrowing the compact pointer word.

use super::PAtomicWeakPtr;
use crate::atomic_weak::{AtomicPointsTo, StoreData};
use crate::thread_view::ViewSeen;
use core::sync::atomic::Ordering;
use vstd::cell::CellId;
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

impl PAtomicWeakPtr<u8> {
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

} // verus!
