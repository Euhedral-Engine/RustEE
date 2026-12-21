// verus: proven
//! Native successor pointer and custody through a LINK handoff.

use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::PAtomicWeakPtr;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::box_lease::BoxLease;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::{
    CellLease, EntryMarker, LinkHandoff, StagedSuccessor, SuccessorRead, SuccessorWrite,
    successor_activation, successor_store_is_latest,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {

broadcast use group_view_history;

#[verifier::accept_recursive_types(T)]
#[repr(transparent)]
pub(in crate::queues) struct ChunkNext<T> {
    atomic: PAtomicWeakPtr<T>,
}

impl<T> ChunkNext<T> {
    pub(in crate::queues) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

} // verus!

#[verus_verify]
impl<T> ChunkNext<T> {
    #[inline(always)]
    #[verus_spec(result =>
        with -> initial: (Tracked<AtomicPointsTo<*mut T>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (ptr::null_mut::<T>(), initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn new() -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakPtr::new(ptr::null_mut());
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }

    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged successor")]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(lease): Tracked<BoxLease<T>>, Tracked(ready): Tracked<ViewSeen>,
            Tracked(entry): Tracked<Option<&EntryRight>>, Ghost(marker): Ghost<EntryMarker<T>>,
            Ghost(slot): Ghost<CellId>, Ghost(empty): Ghost<nat>
            -> staged: (Tracked<StagedSuccessor<T>>, Ghost<StoreData>)
        requires
            self.loc() == old(point).loc(),
            old(point).hist().is_max_timestamp(empty),
            old(point).hist().get_value(empty) == Some(ptr::null_mut::<T>()),
            old(point).get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
            raw == lease.pointer(), raw.addr() != 0,
            ready@ == lease.initialized_at(),
            entry matches Some(right) ==> {
                &&& right.valid()
                &&& marker(lease.value()) == right.activation().0
                &&& old(view)@.contains(right.reset_seen())
            },
        ensures
            final(point).loc() == self.loc(),
            staged.0@.matches(*final(point)),
            staged.0@.write@.cell.lease == lease,
            staged.0@.write@.cell.lease.pointer() == raw,
            staged.0@.write@.cell.stored_at() == final(view)@,
            staged.0@.write@.slot == slot,
            staged.0@.write@.activation == successor_activation(entry),
            staged.1@.order == Ordering::Relaxed,
            staged.1@.timestamp == staged.0@.write@.cell.stamp(),
            empty < staged.1@.timestamp,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn stage(&self, raw: *mut T) {
        proof_decl! {
            let ghost original = lease;
            let ghost prior = *point;
            let ghost incoming = view@;
            let tracked (sealed, seen) = ViewAt::new_incl(lease, view.join(ready));
            *view = seen;
            let ghost before = view@;
            point.get_timestamp_monotonic(before, incoming);
            let tracked staged;
            let ghost receipt;
        }
        verus_exec_expr! {{
            let Ghost(write) = self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(write.order == Ordering::Relaxed);
                assert(store_relaxed(prior, *point, before, view@, raw, write.timestamp, write.message_view));
                successor_store_is_latest(prior, *point, empty, raw, before, view@, write);
                let ghost when = (self.loc(), write.timestamp, view@);
                let ghost occurrence = SuccessorWrite {
                    cell: CellLease { lease: original, write: Ghost(when) },
                    slot, activation: successor_activation(entry),
                };
                staged = StagedSuccessor { lease: sealed, write: Ghost(occurrence) };
                receipt = write;
            }
        }};
        proof_with! { |= (Tracked(staged), Ghost(receipt)) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedSuccessor<T>>, Ghost(link): Ghost<LinkHandoff>,
            Ghost(expected): Ghost<Option<(CellId, nat)>>
            -> taken: (Tracked<BoxLease<T>>, Ghost<SuccessorRead<T>>)
        requires
            self.loc() == point.loc(),
            staged.matches(*point),
            staged.write@.activation == expected,
            link.covers(staged.write@.slot, staged.write@.cell.stored_at(), old(view)@),
        ensures
            taken.0@ == staged.lease.value(),
            taken.1@.write == staged.write@,
            taken.1@.matches(*point),
            taken.1@.before == old(view)@,
            taken.1@.after == final(view)@,
            result == taken.0@.pointer(), result.addr() != 0,
            final(view)@.contains(taken.0@.initialized_at()),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn follow(&self) -> *mut T {
        proof_decl! {
            let ghost original = staged.write@;
            let ghost before = view@;
            assert(before.contains(original.cell.stored_at()));
            point.get_timestamp_monotonic(before, original.cell.stored_at());
            let tracked lease;
            let ghost observed;
        }
        let raw = verus_exec_expr! {{
            let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
            proof {
                assert(read.order == Ordering::Acquire);
                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));
                assert(read.timestamp == original.cell.stamp());
                lease = staged.lease.into_inner(*view);
                observed = SuccessorRead { write: original, read, before, after: view@ };
            }
            value
        }};
        proof_with! { |= (Tracked(lease), Ghost(observed)) }
        raw
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the null reset receipt"
    )]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(followed): Ghost<SuccessorRead<T>> -> reset: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(),
            followed.matches(*old(point)),
            old(view)@.contains(followed.after),
        ensures
            final(point).loc() == self.loc(),
            reset@.order == Ordering::Relaxed,
            followed.read.timestamp < reset@.timestamp,
            store_relaxed(*old(point), *final(point), old(view)@, final(view)@, ptr::null_mut::<T>(),
                reset@.timestamp, reset@.message_view),
            final(point).hist().is_max_timestamp(reset@.timestamp),
            final(point).hist().get_value(reset@.timestamp) == Some(ptr::null_mut::<T>()),
            final(point).get_timestamp(final(view)@) matches Some(seen) && reset@.timestamp <= seen,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn clear(&self) {
        proof_decl! {
            let ghost prior = *point;
            let ghost before = view@;
            point.get_timestamp_monotonic(before, followed.after);
            let ghost reset;
        }
        verus_exec_expr! {{
            let Ghost(write) = self.atomic.store(ptr::null_mut(), Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(write.order == Ordering::Relaxed);
                successor_store_is_latest(prior, *point, followed.read.timestamp, ptr::null_mut(), before, view@, write);
                reset = write;
            }
        }};
        proof_with! { |= Ghost(reset) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires self.loc() == point.loc(), order == Ordering::Relaxed,
        ensures
            read@.order == order,
            load_relaxed(*point, old(view)@, final(view)@, result, read@.timestamp, read@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn load(&self, order: Ordering) -> *mut T {
        let (raw, _read) =
            verus_exec_expr! { self.atomic.load(order, Tracked(view), Tracked(point)) };
        proof_with! { |= _read }
        raw
    }
}
