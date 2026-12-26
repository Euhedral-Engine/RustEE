// verus: proven
//! Native successor pointer and custody through a LINK handoff.

use crate::queues::chunk::boxed_storage::link_types::{
    LinkHandoff, LinkPublication, ReleasedSuccessor, StagedLink,
};
use crate::queues::chunk::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::EMPTY;
use crate::queues::queue_utils::LINK;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::LINK_ADDRESS;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, PAtomicWeakPtr, PAtomicWeakU8};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::{StagedShare, StagedSuccessor, SuccessorRead, acquired_link, published_link};
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::{
    CellLease, SuccessorWrite, successor_activation, successor_store_is_latest,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed, store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[verifier::accept_recursive_types(T)]
#[repr(transparent)]
pub(in crate::queues) struct ChunkNext<T> {
    atomic: PAtomicWeakPtr<T>,
}

impl<T> ChunkNext<T> {
    pub(in crate::queues) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

} // verus!

verus! {

#[verifier::atomic]
#[inline(always)]
#[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
pub(in crate::queues) fn publish_byte_link<T>(tag: &PAtomicWeakU8,
    Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(staged): Tracked<StagedLink<T>>, Tracked(successor): Tracked<&AtomicPointsTo<*mut T>>, Ghost(vacant): Ghost<nat>,
) -> (published: (Tracked<LinkPublication<T, u8>>, Tracked<Option<ReleasedSuccessor<T>>>))
    requires
        tag.loc() == old(point).loc(), tag.loc() == staged.write().slot,
        staged.write().cell.matches(*successor),
        staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending,
        old(view)@.contains(staged.write().cell.stored_at()),
        sees_latest(*old(point), old(view)@, vacant),
        old(view)@.contains(old(point).hist().thread_view(vacant)),
        old(point).hist().get_value(vacant) == Some(EMPTY),
    ensures
        sees_latest(*final(point), final(view)@, published.0@.receipt().timestamp),
        vacant < published.0@.receipt().timestamp,
        published.0@.receipt().order == Ordering::Release,
        published.0@.receipt().message_view.contains(old(point).hist().thread_view(vacant)),
        published.0@.successor() == staged.write(), published.0@.marker() == LINK,
        published.0@.recorded_by(*final(point)), final(view)@.contains(old(view)@),
        store_release(*old(point), *final(point), old(view)@, final(view)@, LINK,
            published.0@.receipt().timestamp, published.0@.receipt().message_view),
        ReleasedSuccessor::issued(staged, published.0@.receipt(), published.1@),
    opens_invariants none
    no_unwind
{
    let ghost prior = *point;
    let ghost before = view@;
    let Ghost(release) = tag.store(LINK, Ordering::Release, Tracked(view), Tracked(point));
    proof { published_latest(prior, *point, before, view@, LINK, vacant, release); }
    let tracked (published, producer) = published_link(staged, prior, *point, LINK, before, view@, release);
    (Tracked(published), Tracked(producer))
}

#[verifier::atomic]
#[inline(always)]
#[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
pub(in crate::queues) fn observe_byte_link<T>(tag: &PAtomicWeakU8,
    Tracked(point): Tracked<&AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(published): Tracked<Option<&LinkPublication<T, u8>>>,
) -> (observed: (u8, (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)))
    requires
        tag.loc() == point.loc(),
        published matches Some(release) ==> release.recorded_by(*point),
    ensures
        observed.1.1@.order == Ordering::Acquire,
        load_acquire(*point, old(view)@, final(view)@, observed.0, observed.1.1@.timestamp, observed.1.1@.message_view),
        observed.1.0@.is_some() == (
            published matches Some(release) && observed.1.1@.timestamp == release.receipt().timestamp
        ),
        observed.1.0@ matches Some(handoff) ==> {
            &&& observed.0 == published.unwrap().marker()
            &&& handoff.receipt() == observed.1.1@
            &&& handoff.acquired_from(published.unwrap(), final(view)@)
        },
    opens_invariants none
    no_unwind
{
    let ghost before = view@;
    let (value, Ghost(read)) = tag.load(Ordering::Acquire, Tracked(view), Tracked(point));
    let tracked handoff = match published {
        Some(release) => acquired_link(release, *point, value, before, view@, read),
        None => None,
    };
    (value, (Tracked(handoff), Ghost(read)))
}

#[verifier::atomic]
#[inline(always)]
#[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
pub(in crate::queues) fn publish_pointer_link<T>(tag: &PAtomicWeakPtr<u8>, marker: *mut u8,
    Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(staged): Tracked<StagedLink<T>>, Tracked(successor): Tracked<&AtomicPointsTo<*mut T>>, Ghost(vacant): Ghost<nat>,
) -> (published: (Tracked<LinkPublication<T, *mut u8>>, Tracked<Option<ReleasedSuccessor<T>>>))
    requires
        tag.loc() == old(point).loc(), tag.loc() == staged.write().slot,
        marker.addr() == LINK_ADDRESS,
        staged.write().cell.matches(*successor),
        staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending,
        old(view)@.contains(staged.write().cell.stored_at()),
        sees_latest(*old(point), old(view)@, vacant),
        old(view)@.contains(old(point).hist().thread_view(vacant)),
        old(point).hist().get_value(vacant) == Some(ptr::null_mut::<u8>()),
    ensures
        sees_latest(*final(point), final(view)@, published.0@.receipt().timestamp),
        vacant < published.0@.receipt().timestamp,
        published.0@.receipt().order == Ordering::Release,
        published.0@.receipt().message_view.contains(old(point).hist().thread_view(vacant)),
        published.0@.successor() == staged.write(), published.0@.marker() == marker,
        published.0@.recorded_by(*final(point)), final(view)@.contains(old(view)@),
        store_release(*old(point), *final(point), old(view)@, final(view)@, marker,
            published.0@.receipt().timestamp, published.0@.receipt().message_view),
        ReleasedSuccessor::issued(staged, published.0@.receipt(), published.1@),
    opens_invariants none
    no_unwind
{
    let ghost prior = *point;
    let ghost before = view@;
    let Ghost(release) = tag.store(marker, Ordering::Release, Tracked(view), Tracked(point));
    proof { published_latest(prior, *point, before, view@, marker, vacant, release); }
    let tracked (published, producer) = published_link(staged, prior, *point, marker, before, view@, release);
    (Tracked(published), Tracked(producer))
}

} // verus!

#[verus_verify]
#[inline(always)]
#[allow(
    clippy::extra_unused_type_parameters,
    reason = "slot custody and receipts erase from the native tag access"
)]
#[verus_spec(result =>
    with Tracked(point): Tracked<&AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(published): Tracked<Option<&LinkPublication<T, *mut u8>>>
        -> observed: (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)
    requires
        tag.loc() == point.loc(),
        published matches Some(release) ==> release.recorded_by(*point),
    ensures
        observed.1@.order == Ordering::Acquire,
        load_acquire(*point, old(view)@, final(view)@, result, observed.1@.timestamp, observed.1@.message_view),
        observed.0@.is_some() == (
            published matches Some(release) && observed.1@.timestamp == release.receipt().timestamp
        ),
        observed.0@ matches Some(handoff) ==> {
            &&& result == published.unwrap().marker()
            &&& handoff.receipt() == observed.1@
            &&& handoff.acquired_from(published.unwrap(), final(view)@)
        },
    opens_invariants none
    no_unwind
)]
#[allow(
    dead_code,
    reason = "checked growing and slot proof callers inspect this observation"
)]
pub(in crate::queues) fn observe_pointer_link<T>(tag: &PAtomicWeakPtr<u8>) -> *mut u8 {
    proof_decl! { let ghost before = view@; let tracked handoff; let ghost observed; }
    let value = verus_exec_expr! {{
        let (value, Ghost(read)) = tag.load(Ordering::Acquire, Tracked(view), Tracked(point));
        proof {
            handoff = match published {
                Some(release) => acquired_link(release, *point, value, before, view@, read),
                None => None,
            };
            observed = read;
        }
        value
    }};
    proof_with! { |= (Tracked(handoff), Ghost(observed)) }
    value
}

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
    pub(in crate::queues::chunk) fn new() -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakPtr::new(ptr::null_mut());
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ChunkNext<Chunk<T, S>> {
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof returns the staged successor")]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(lease): Tracked<ChunkLease<T, S>>, Tracked(ready): Tracked<ViewSeen>,
            Tracked(entry): Tracked<Option<&EntryRight>>,
            Ghost(slot): Ghost<CellId>, Ghost(empty): Ghost<nat>
            -> staged: (Tracked<StagedSuccessor<T, S>>, Tracked<StagedLink<Chunk<T, S>>>, Ghost<StoreData>)
        requires
            self.loc() == old(point).loc(),
            old(point).hist().is_max_timestamp(empty),
            old(point).hist().get_value(empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
            old(point).get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
            lease.binds(raw), raw == lease.pointer(), raw.addr() != 0,
            ready@ == lease.initialized_at(),
            entry matches Some(right) ==> {
                &&& right.valid()
                &&& lease.chunk_value().entry_location() == right.activation().0
                &&& old(view)@.contains(right.reset_seen())
            },
        ensures
            final(point).loc() == self.loc(),
            staged.0@.matches(*final(point)),
            staged.0@.write().cell.loc() == self.loc(),
            staged.0@.custody() == lease,
            staged.0@.write().cell.lease == lease.allocation_identity(),
            staged.0@.write().cell.lease.pointer() == raw,
            staged.0@.write().cell.stored_at() == final(view)@,
            staged.0@.write().slot == slot,
            staged.0@.write().activation == successor_activation(entry),
            staged.2@.order == Ordering::Relaxed,
            staged.2@.timestamp == staged.0@.write().cell.stamp(),
            staged.1@.write() == staged.0@.write(), staged.1@.source().is_none(),
            staged.1@.write().cell.matches(*final(point)),
            empty < staged.2@.timestamp,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn stage(&self, raw: *mut Chunk<T, S>) {
        proof_decl! {
            lease.expose_allocation_identity();
            let ghost original = lease.allocation_identity();
            let ghost prior = *point;
            let ghost incoming = view@;
            let ghost initialized = ready@;
            let tracked joined = view.join(ready);
            let tracked (sealed, seen) = ViewAt::new_incl(lease, joined);
            *view = seen;
            let ghost before = view@;
            ThreadView::contains_trans(before, joined@, initialized);
            point.get_timestamp_monotonic(before, incoming);
            let tracked staged;
            let tracked staged_link;
            let ghost receipt;
        }
        verus_exec_expr! {{
            let Ghost(write) = self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(write.order == Ordering::Relaxed);
                assert(store_relaxed(prior, *point, before, view@, raw, write.timestamp, write.message_view));
                successor_store_is_latest(prior, *point, empty, raw, before, view@, write);
                ThreadView::contains_trans(view@, before, initialized);
                let ghost when = (self.loc(), write.timestamp, view@);
                let ghost occurrence = SuccessorWrite {
                    cell: CellLease { lease: original, write: Ghost(when) },
                    slot, activation: successor_activation(entry),
                };
                assert(occurrence.cell.loc() == point.loc());
                assert(point.hist().is_max_timestamp(write.timestamp));
                assert(point.hist().value(write.timestamp) == original.pointer());
                assert(point.get_timestamp(view@) matches Some(timestamp) && write.timestamp <= timestamp);
                assert(view@.contains(original.initialized_at()));
                assert(original.pointer().addr() != 0);
                assert(occurrence.cell.matches(*point));
                let tracked pair = StagedSuccessor::seal(sealed, occurrence, *point);
                staged = pair.0;
                staged_link = pair.1;
                receipt = write;
            }
        }};
        proof_with! { |= (Tracked(staged), Tracked(staged_link), Ghost(receipt)) }
        ()
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the staged successor share"
    )]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(share): Tracked<Frac<ChunkLease<T, S>>>, Tracked(ready): Tracked<ViewSeen>,
            Tracked(entry): Tracked<Option<&EntryRight>>,
            Ghost(slot): Ghost<CellId>, Ghost(empty): Ghost<nat>
            -> staged: (Tracked<StagedShare<T, S>>, Tracked<StagedLink<Chunk<T, S>>>, Ghost<StoreData>)
        requires
            self.loc() == old(point).loc(),
            old(point).hist().is_max_timestamp(empty),
            old(point).hist().get_value(empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
            old(point).get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
            share.resource().binds(raw), raw == share.resource().pointer(), raw.addr() != 0,
            ready@ == share.resource().initialized_at(),
            entry matches Some(right) ==> {
                &&& right.valid()
                &&& share.resource().chunk_value().entry_location() == right.activation().0
                &&& old(view)@.contains(right.reset_seen())
            },
        ensures
            final(point).loc() == self.loc(),
            staged.0@.matches(*final(point)),
            staged.0@.write().cell.loc() == self.loc(),
            staged.0@.custody() == share,
            staged.0@.write().cell.lease == share.resource().allocation_identity(),
            staged.0@.write().cell.lease.pointer() == raw,
            staged.0@.write().cell.stored_at() == final(view)@,
            staged.0@.write().slot == slot,
            staged.0@.write().activation == successor_activation(entry),
            staged.2@.order == Ordering::Relaxed,
            staged.2@.timestamp == staged.0@.write().cell.stamp(),
            staged.1@.write() == staged.0@.write(), staged.1@.source().is_none(),
            staged.1@.write().cell.matches(*final(point)),
            empty < staged.2@.timestamp,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn stage_share(&self, raw: *mut Chunk<T, S>) {
        proof_decl! {
            share.resource().expose_allocation_identity();
            let ghost original = share.resource().allocation_identity();
            let ghost prior = *point;
            let ghost incoming = view@;
            let ghost initialized = ready@;
            let tracked joined = view.join(ready);
            let tracked (sealed, seen) = ViewAt::new_incl(share, joined);
            *view = seen;
            let ghost before = view@;
            ThreadView::contains_trans(before, joined@, initialized);
            point.get_timestamp_monotonic(before, incoming);
            let tracked staged;
            let tracked staged_link;
            let ghost receipt;
        }
        verus_exec_expr! {{
            let Ghost(write) = self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(write.order == Ordering::Relaxed);
                assert(store_relaxed(prior, *point, before, view@, raw, write.timestamp, write.message_view));
                successor_store_is_latest(prior, *point, empty, raw, before, view@, write);
                ThreadView::contains_trans(view@, before, initialized);
                let ghost when = (self.loc(), write.timestamp, view@);
                let ghost occurrence = SuccessorWrite {
                    cell: CellLease { lease: original, write: Ghost(when) },
                    slot, activation: successor_activation(entry),
                };
                assert(occurrence.cell.loc() == point.loc());
                assert(point.hist().is_max_timestamp(write.timestamp));
                assert(point.hist().value(write.timestamp) == original.pointer());
                assert(point.get_timestamp(view@) matches Some(timestamp) && write.timestamp <= timestamp);
                assert(view@.contains(original.initialized_at()));
                assert(original.pointer().addr() != 0);
                assert(occurrence.cell.matches(*point));
                let tracked pair = StagedShare::seal(sealed, occurrence, *point);
                staged = pair.0;
                staged_link = pair.1;
                receipt = write;
            }
        }};
        proof_with! { |= (Tracked(staged), Tracked(staged_link), Ghost(receipt)) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedSuccessor<T, S>>, Tracked(link): Tracked<LinkHandoff<Chunk<T, S>>>,
            Ghost(expected): Ghost<Option<(CellId, nat)>>
            -> taken: (Tracked<ChunkLease<T, S>>, Tracked<SuccessorRead<Chunk<T, S>>>)
        requires
            self.loc() == point.loc(),
            staged.matches(*point),
            staged.write().activation == expected,
            link.covers(staged.write(), old(view)@),
        ensures
            taken.0@ == staged.custody(),
            taken.0@.binds(result),
            taken.1@.write() == staged.write(),
            taken.0@.allocation_identity() == taken.1@.write().cell.lease,
            taken.1@.write().cell.lease.pointer() == result,
            taken.1@.matches(*point),
            taken.1@.link_receipt() == link.receipt(),
            taken.1@.link_receipt().order == Ordering::Acquire,
            final(view)@.contains(taken.1@.link_receipt().message_view),
            taken.1@.before() == old(view)@,
            taken.1@.after() == final(view)@,
            result == taken.0@.pointer(), result.addr() != 0,
            final(view)@.contains(taken.1@.write().cell.stored_at()),
            final(view)@.contains(taken.0@.initialized_at()),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "verified successor follow retained for unit proof clients"
    )]
    pub(in crate::queues) fn follow(&self) -> *mut Chunk<T, S> {
        proof_decl! {
            let ghost original = staged.write();
            let ghost before = view@;
            staged.match_write(*point);
            link.visible(original, before);
            point.get_timestamp_monotonic(before, original.cell.stored_at());
            let tracked lease;
            let tracked observed;
        }
        let raw = verus_exec_expr! {{
            let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
            proof {
                assert(read.order == Ordering::Acquire);
                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));
                assert(read.timestamp == original.cell.stamp());
                assert(value == original.cell.lease.pointer());
                lease = staged.into_owned(*point, *view);
                lease.expose_allocation_identity();
                observed = SuccessorRead::confirm(original, *point, read, link, before, view@);
            }
            value
        }};
        proof_with! { |= (Tracked(lease), Tracked(observed)) }
        raw
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedShare<T, S>>, Tracked(link): Tracked<LinkHandoff<Chunk<T, S>>>
            -> taken: (Tracked<Frac<ChunkLease<T, S>>>, Tracked<SuccessorRead<Chunk<T, S>>>)
        requires
            self.loc() == point.loc(),
            staged.matches(*point),
            link.covers(staged.write(), old(view)@),
        ensures
            taken.0@ == staged.custody(),
            taken.0@.resource().binds(result),
            taken.1@.write() == staged.write(),
            taken.0@.resource().allocation_identity() == taken.1@.write().cell.lease,
            taken.1@.write().cell.lease.pointer() == result,
            taken.1@.matches(*point),
            taken.1@.link_receipt() == link.receipt(),
            taken.1@.link_receipt().order == Ordering::Acquire,
            final(view)@.contains(taken.1@.link_receipt().message_view),
            taken.1@.before() == old(view)@,
            taken.1@.after() == final(view)@,
            result == taken.0@.resource().pointer(), result.addr() != 0,
            final(view)@.contains(taken.1@.write().cell.stored_at()),
            final(view)@.contains(taken.0@.resource().initialized_at()),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn follow_share(&self) -> *mut Chunk<T, S> {
        proof_decl! {
            let ghost original = staged.write();
            let ghost before = view@;
            staged.match_write(*point);
            link.visible(original, before);
            point.get_timestamp_monotonic(before, original.cell.stored_at());
            let tracked share;
            let tracked observed;
        }
        let raw = verus_exec_expr! {{
            let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
            proof {
                assert(read.order == Ordering::Acquire);
                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));
                assert(read.timestamp == original.cell.stamp());
                assert(value == original.cell.lease.pointer());
                share = staged.into_share(*point, *view);
                share.resource().expose_allocation_identity();
                observed = SuccessorRead::confirm(original, *point, read, link, before, view@);
            }
            value
        }};
        proof_with! { |= (Tracked(share), Tracked(observed)) }
        raw
    }
}

#[verus_verify]
impl<T> ChunkNext<T> {
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the null reset receipt"
    )]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(followed): Tracked<SuccessorRead<T>> -> reset: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(),
            followed.matches(*old(point)),
            old(view)@.contains(followed.after()),
        ensures
            final(point).loc() == self.loc(),
            reset@.order == Ordering::Relaxed,
            followed.receipt().timestamp < reset@.timestamp,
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
            followed.visible(*point, before);
            let ghost reset;
        }
        verus_exec_expr! {{
            let Ghost(write) = self.atomic.store(ptr::null_mut(), Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(write.order == Ordering::Relaxed);
                successor_store_is_latest(prior, *point, followed.receipt().timestamp, ptr::null_mut(), before, view@, write);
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
