// verus: proven
//! Native slot tags and checked LINK receipt dispatch.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, PAtomicWeakU8};
use vstd::prelude::*;

mod bounded_consumer;
pub(in crate::queues) mod mp_consume;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod mp_consumer_window;
pub(in crate::queues) mod returned;
mod tagged_release;

#[cfg(verus_keep_ghost)]
pub(super) use tagged_release::TaggedCommit;
#[cfg(verus_keep_ghost)]
pub(super) use tagged_release::TaggedRelease;

use super::boxed_storage::link_types::{
    Exchange, LinkHandoff, LinkOffer, LinkPublication, Progress, ReleasedSuccessor, StagedLink,
};
use super::link_clear::LinkPublisher;
#[cfg(verus_keep_ghost)]
use super::link_clear::{expose_compact_link_words, expose_tagged_link_words};
use super::successor::native;
#[cfg(verus_keep_ghost)]
use super::successor::verus::exchange::{
    Acquired, claim_for, deposit, inspect, vacant as take_vacant, withdraw,
};
use super::{CompactPointer, LINK_ADDRESS, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{EMPTY, LINK};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::live_parts_valid;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalReader, cell_valid, current, physical_parts_valid,
    read_has_no_other_state,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontRead, classify_acquire, visible_front};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use core::ptr;
use euhedral_weak_memory::atomic_weak::PeekPublication;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed, store_release,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::invariant::pointer_publication::PeekWriteTransition;
use vstd::invariant::InvariantPredicate;

use euhedral_weak_memory::thread_view::{Objective, ViewSeen};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::open_atomic_invariant;

verus! {
broadcast use {group_thread_view_axioms, group_view_history};

#[repr(transparent)]
pub(super) struct ByteTag { pub(super) atomic: PAtomicWeakU8 }
impl ByteTag {
    pub(super) open spec fn loc(&self) -> CellId { self.atomic.loc() }

    #[inline(always)]
    pub(super) fn raw_atomic(&self) -> (atomic: &PAtomicWeakU8)
        ensures atomic.loc() == self.loc(),
        opens_invariants none
        no_unwind
    {
        &self.atomic
    }
}
}

verus! {

impl ByteTag {
    #[verifier::atomic]
    #[inline(always)]
    #[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
    pub(super) fn observe_link<T>(
        &self, Tracked(point): Tracked<&AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(published): Tracked<Option<&LinkPublication<T, u8>>>,
    ) -> (observed: (u8, (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)))
        requires
            self.loc() == point.loc(),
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
        native::observe_byte_link::<T>(&self.atomic, Tracked(point), Tracked(view), Tracked(published))
    }
}

}

#[verus_verify]
impl ByteTag {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<AtomicPointsTo<u8>>, Ghost(tip): Ghost<nat>
        requires old(self).loc() == point.loc(), point.hist().is_max_timestamp(tip),
        ensures *result == point.hist().value(tip),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn word_for_drop(&mut self) -> &mut u8 {
        verus_exec_expr! { self.atomic.word_for_drop(Tracked(point), Ghost(tip)) }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<AtomicPointsTo<u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == init.0@.loc(),
            init.0@.hist().is_singleton(init.2@, (value, init.1@@)),
            init.0@.get_timestamp(init.1@@) == Some(init.2@),
    )]
    pub(super) fn new(value: u8) -> Self {
        let (native, _point, _view, _stamp) = PAtomicWeakU8::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic: native }
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            write@.order == order,
            if order == Ordering::Relaxed {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            } else {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the write receipt")]
    pub(super) fn store(&self, value: u8, order: Ordering) {
        let _write =
            verus_exec_expr! { self.atomic.store(value, order, Tracked(view), Tracked(point)) };
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedLink<T>>, Tracked(successor): Tracked<&AtomicPointsTo<*mut T>>, Ghost(vacant): Ghost<nat>
            -> published: (Tracked<LinkPublication<T, u8>>, Tracked<Option<ReleasedSuccessor<T>>>)
        requires
            self.loc() == old(point).loc(), self.loc() == staged.write().slot,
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
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn publish_link<T>(&self) {
        #[allow(unused_variables, reason = "the receipts erase from native Rust")]
        let receipts = verus_exec_expr! { native::publish_byte_link::<T>(
            &self.atomic, Tracked(point), Tracked(view), Tracked(staged), Ghost(*successor), Ghost(vacant),
        ) };
        proof_with! { |= receipts }
        ()
    }

    /// A vacancy observation retains the exchange. The matching LINK transfers its tag and claim.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the growing consumer supplies the erased exchange"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&Exchange<C, u8>>, Tracked(reader): Tracked<&mut Progress<C, u8>>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
            -> out: (Tracked<Option<Acquired<C, u8>>>, Ghost<LoadData>)
        requires
            self.loc() == shared.constant().prior.loc(),
            old(reader).id() == shared.constant().receiver, old(reader)@.is_none(),
            sees_latest(shared.constant().prior, old(view)@, vacant),
            shared.constant().prior.hist().get_value(vacant) == Some(EMPTY),
            forall |word| #[trigger] (shared.constant().link)(word) ==> word == LINK,
        ensures
            final(view)@.contains(old(view)@), final(reader).id() == old(reader).id(),
            result == EMPTY || result == LINK,
            out.0@.is_some() == (result == LINK),
            out.1@.order == Ordering::Acquire,
            result == EMPTY ==> final(reader)@.is_none() && out.1@.timestamp == vacant,
            result == EMPTY ==> load_acquire(shared.constant().prior, old(view)@, final(view)@,
                result, out.1@.timestamp, out.1@.message_view),
            out.0@ matches Some((point, publication, link, token)) ==> {
                &&& final(reader)@ == Some((publication, point))
                &&& point.loc() == self.loc()
                &&& publication.recorded_by(point) && publication.marker() == LINK
                &&& link.receipt() == out.1@ && link.acquired_from(&publication, final(view)@)
                &&& sees_latest(point, final(view)@, out.1@.timestamp)
                &&& load_acquire(point, old(view)@, final(view)@, result, out.1@.timestamp, out.1@.message_view)
                &&& token.is_some() == shared.constant().marker.is_some()
                &&& token matches Some(found) ==> claim_for(found, shared.constant().marker.unwrap(), publication)
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(super) fn acquire_boundary<C>(&self) -> u8 {
        proof_decl! { let tracked taken; let ghost read; }
        let result = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let ghost before = view@;
                let tracked (owners, point, msg, publication) = inspect(key, state, reader);
                let tracked prior = if publication.is_some() { Some(publication.tracked_borrow()) } else { None };
                let (value, (Tracked(found), Ghost(load))) = native::observe_byte_link::<C>(
                    &self.atomic, Tracked(&point), Tracked(view), Tracked(prior),
                );
                observed = value;
                proof {
                    read = load;
                    point.get_timestamp_loc(key.prior, before);
                    if found.is_some() {
                        let tracked link = found.tracked_unwrap();
                        let tracked (retired, token) = withdraw(key, owners, reader, point, msg.tracked_unwrap(), &link, view@);
                        state = retired;
                        taken = Some((point, publication.tracked_unwrap(), link, token));
                    } else {
                        assert(load.timestamp == vacant);
                        assert(value == EMPTY);
                        point.get_timestamp_loc(key.prior, view@);
                        taken = None;
                        state = (owners, Some((point, msg)));
                    }
                }
            });
            observed
        }};
        proof_with! { |= (Tracked(taken), Ghost(read)) }
        result
    }

    /// The normal tagged Acquire, using the live bounded window's exact cell history.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "bounded proof clients supply the erased live physical invariant"
    )]
    #[verus_spec(observed =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, u8>>,
            Tracked(reader): Tracked<&PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Ghost<FrontRead<u8>>
        requires
            shared.is_bounded(),
            reader.id() == shared.constant().reader, !reader@.claimed(), !reader@.parked,
            old(view)@.contains(reader@.seen),
            shared.constant().index(reader@.ticket) < shared.constant().window.cells.len(),
            self.loc() == shared.constant().window.cells[shared.constant().index(reader@.ticket) as int],
        ensures
            receipt@.at(self.loc(), reader@.ticket, shared.constant().index(reader@.ticket),
                shared.constant().vacancy, old(view)@, final(view)@),
            receipt@.word == observed,
            observed == shared.constant().vacancy || (shared.constant().payload)(observed),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(super) fn observe_bounded<R: Objective, E: Objective>(&self) -> u8 {
        proof_decl! { let ghost receipt; }
        let result = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                let tracked state = &live.0;
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket);
                let ghost before = view@;
                proof {
                    live_parts_valid(key, *live);
                    physical_parts_valid(key, *state);
                    state.1.1.1.0.0.agree(reader);
                    assert(index < key.window.cells.len());
                }
                let ghost front = current(state.1.1.0@, index);
                let tracked (point, vacancy) = state.1.0.tracked_borrow(index);
                proof {
                    assert(cell_valid(key, index, state.1.0[index], front, reader@.seen));
                    point.get_timestamp_monotonic(view@, vacancy@.1);
                }
                let (raw, Ghost(load)) =
                    self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
                value = raw;
                proof {
                    read_has_no_other_state(key, *point, before, view@, raw, load);
                    classify_acquire(*point, before, view@, vacancy@.0, key.vacancy, front, raw, load);
                    if load.timestamp != vacancy@.0 {
                        ThreadView::contains_trans(view@, before, vacancy@.1);
                        visible_front(
                            *point, vacancy@.0, key.vacancy, front.unwrap(), vacancy@.1, view@,
                        );
                    }
                    receipt = FrontRead {
                        point: *point, ticket: reader@.ticket, index, word: raw, before, after: view@,
                        read: load, empty: vacancy@.0, current: front,
                        publication: if load.timestamp == vacancy@.0 { None } else { front },
                    };
                }
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        result
    }
}

verus! {
#[repr(transparent)]
pub(super) struct PointerTag { pub(super) atomic: PAtomicWeakPtr<u8> }
impl PointerTag {
    pub(super) open spec fn loc(&self) -> CellId { self.atomic.loc() }

    #[inline(always)]
    pub(super) fn raw_atomic(&self) -> (atomic: &PAtomicWeakPtr<u8>)
        ensures atomic.loc() == self.loc(),
        opens_invariants none
        no_unwind
    {
        &self.atomic
    }
}
}

#[verus_verify]
impl PointerTag {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<AtomicPointsTo<*mut u8>>, Ghost(tip): Ghost<nat>
        requires old(self).loc() == point.loc(), point.hist().is_max_timestamp(tip),
        ensures *result == point.hist().value(tip),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn word_for_drop(&mut self) -> &mut *mut u8 {
        verus_exec_expr! { self.atomic.word_for_drop(Tracked(point), Ghost(tip)) }
    }

    /// # Safety
    ///
    /// Prior writes must happen before the borrow. Later writes must happen after it ends.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&'a AtomicPointsTo<*mut u8>>,
            Tracked(view): Tracked<&ViewSeen>, Tracked(publication): Tracked<&PeekPublication>
        requires
            self.loc() == point.loc(),
            publication.recorded_by(*point),
            point.hist().is_max_timestamp(publication.timestamp()),
            point.covers_messages(publication.timestamp(), view@),
            point.get_timestamp(view@) matches Some(seen) && publication.timestamp() <= seen,
            view@.contains(publication.message_view()),
        ensures *result == point.hist().value(publication.timestamp()),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the history borrow to the returned word"
    )]
    pub(super) unsafe fn borrow_word_for_peek<'a>(&'a self) -> &'a *mut u8 {
        // SAFETY: The caller orders prior writes before the borrow and future writes after it.
        verus_exec_expr! { unsafe { self.atomic.borrow_word_for_peek(Tracked(point), Tracked(view), Tracked(publication)) } }
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> publication: Tracked<PeekPublication>
        requires self.loc() == old(point).loc(),
        ensures
            publication@.recorded_by(*final(point)),
            publication@.value() == value,
            store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                publication@.timestamp(), publication@.message_view()),
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the publication")]
    pub(super) fn publish_value(&self, value: *mut u8) {
        let _publication =
            verus_exec_expr! { self.atomic.store_for_peek(value, Tracked(point), Tracked(view)) };
        proof_with! { |= _publication }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<AtomicPointsTo<*mut u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == init.0@.loc(),
            init.0@.hist().is_singleton(init.2@, (value, init.1@@)),
            init.0@.get_timestamp(init.1@@) == Some(init.2@),
    )]
    pub(super) fn new(value: *mut u8) -> Self {
        let (native, _point, _view, _stamp) = PAtomicWeakPtr::<u8>::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic: native }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires self.loc() == point.loc(), order == Ordering::Relaxed,
        ensures
            read@.order == order,
            load_relaxed(*point, old(view)@, final(view)@, result, read@.timestamp, read@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn load(&self, order: Ordering) -> *mut u8 {
        let (value, _read) =
            verus_exec_expr! { self.atomic.load(order, Tracked(view), Tracked(point)) };
        proof_with! { |= _read }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            write@.order == order,
            if order == Ordering::Relaxed {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            } else {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    write@.timestamp, write@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(clippy::unused_unit, reason = "the proof returns the write receipt")]
    pub(super) fn store(&self, value: *mut u8, order: Ordering) {
        let _write =
            verus_exec_expr! { self.atomic.store(value, order, Tracked(view), Tracked(point)) };
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedLink<T>>, Tracked(successor): Tracked<&AtomicPointsTo<*mut T>>, Ghost(vacant): Ghost<nat>
            -> published: (Tracked<LinkPublication<T, *mut u8>>, Tracked<Option<ReleasedSuccessor<T>>>)
        requires
            self.loc() == old(point).loc(), self.loc() == staged.write().slot,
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
    )]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "LINK custody erases from native code"
    )]
    pub(super) fn publish_link<T>(&self, marker: *mut u8) {
        #[allow(unused_variables, reason = "the receipts erase from native Rust")]
        let receipts = verus_exec_expr! { native::publish_pointer_link::<T>(
            &self.atomic, marker, Tracked(point), Tracked(view), Tracked(staged), Ghost(*successor), Ghost(vacant),
        ) };
        proof_with! { |= receipts }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(published): Tracked<Option<&LinkPublication<T, *mut u8>>>
            -> observed: (Tracked<Option<LinkHandoff<T>>>, Ghost<LoadData>)
        requires
            self.loc() == point.loc(),
            published matches Some(release) ==> release.recorded_by(*point),
        ensures
            observed.1@.order == Ordering::Acquire,
            load_acquire(*point, old(view)@, final(view)@, result,
                observed.1@.timestamp, observed.1@.message_view),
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
        clippy::extra_unused_type_parameters,
        reason = "LINK custody erases from native code"
    )]
    #[allow(
        dead_code,
        reason = "checked growing and slot proof callers inspect this observation"
    )]
    pub(super) fn observe_link<T>(&self) -> *mut u8 {
        proof_decl! { let tracked handoff; let ghost read; }
        let result = {
            proof_with! { Tracked(point), Tracked(view), Tracked(published) => (Tracked(handoff), Ghost(read)) }
            native::observe_pointer_link::<T>(&self.atomic)
        };
        proof_with! { |= (Tracked(handoff), Ghost(read)) }
        result
    }

    /// The native pointer Acquire, using the live bounded window's exact cell history.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "bounded proof clients supply the erased live physical invariant"
    )]
    #[verus_spec(observed =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, *mut u8>>,
            Tracked(reader): Tracked<&PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Ghost<FrontRead<*mut u8>>
        requires
            shared.is_bounded(),
            reader.id() == shared.constant().reader, !reader@.claimed(), !reader@.parked,
            old(view)@.contains(reader@.seen),
            shared.constant().index(reader@.ticket) < shared.constant().window.cells.len(),
            self.loc() == shared.constant().window.cells[shared.constant().index(reader@.ticket) as int],
        ensures
            receipt@.at(self.loc(), reader@.ticket, shared.constant().index(reader@.ticket),
                shared.constant().vacancy, old(view)@, final(view)@),
            receipt@.word == observed,
            observed == shared.constant().vacancy || (shared.constant().payload)(observed),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(super) fn observe_bounded<R: Objective, E: Objective>(&self) -> *mut u8 {
        proof_decl! { let ghost receipt; }
        let result = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_borrow_bounded(&spsc, shared.spsc_key());
                let tracked state = &live.0;
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket);
                let ghost before = view@;
                proof {
                    live_parts_valid(key, *live);
                    physical_parts_valid(key, *state);
                    state.1.1.1.0.0.agree(reader);
                    assert(index < key.window.cells.len());
                }
                let ghost front = current(state.1.1.0@, index);
                let tracked (point, vacancy) = state.1.0.tracked_borrow(index);
                proof {
                    assert(cell_valid(key, index, state.1.0[index], front, reader@.seen));
                    point.get_timestamp_monotonic(view@, vacancy@.1);
                }
                let (raw, Ghost(load)) =
                    self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
                value = raw;
                proof {
                    read_has_no_other_state(key, *point, before, view@, raw, load);
                    classify_acquire(*point, before, view@, vacancy@.0, key.vacancy, front, raw, load);
                    if load.timestamp != vacancy@.0 {
                        ThreadView::contains_trans(view@, before, vacancy@.1);
                        visible_front(
                            *point, vacancy@.0, key.vacancy, front.unwrap(), vacancy@.1, view@,
                        );
                    }
                    receipt = FrontRead {
                        point: *point, ticket: reader@.ticket, index, word: raw, before, after: view@,
                        read: load, empty: vacancy@.0, current: front,
                        publication: if load.timestamp == vacancy@.0 { None } else { front },
                    };
                }
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        result
    }
}

verus! {

impl PointerTag {
    #[inline(always)]
    pub(super) fn release_for_peek_in<K, S: Objective, P: InvariantPredicate<K, S>, R: PeekWriteTransition<K, S, P>>(
        &self, value: *mut u8, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(invariant): Tracked<&ObjectiveInvariant<K, S, P>>, Tracked(request): Tracked<R>,
    ) -> (out: (Tracked<R::Completed>, Ghost<PeekPublication>))
        requires request.ready(invariant.constant(), (self.loc(), value, old(view)@)),
        ensures
            request.completed(invariant.constant(), (self.loc(), value, old(view)@), out.1@, out.0@, final(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    {
        self.atomic.store_for_peek_in::<K, S, P, R>(value, Tracked(view), Tracked(invariant), Tracked(request))
    }
}

} // verus!

#[verus_verify]
impl<T> LinkPublisher for TaggedSlot<T> {
    #[allow(
        clippy::type_complexity,
        reason = "the ghost receipts erase from the plain build"
    )]
    #[inline(always)]
    unsafe fn publish_linked<C>(
        &self,
        _shared: Tracked<&Exchange<C, u8>>,
        _writer: Tracked<&mut Progress<C, u8>>,
        _claim: Tracked<LinkOffer>,
        _view: Tracked<&mut ViewSeen>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _vacant: Ghost<nat>,
    ) -> (
        Ghost<LinkPublication<C, u8>>,
        Ghost<AtomicPointsTo<u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked claim = _claim.get();
            let tracked view = _view.get();
            let tracked staged = _staged.get();
            let tracked successor = _successor.get();
            let ghost vacant = _vacant@;
            let ghost made;
            let ghost written;
            let tracked freed;
            expose_tagged_link_words(self, LINK);
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let tracked (owners, mut point) = take_vacant(shared.constant(), state, writer);
                let (Tracked(publication), Tracked(producer)) = native::publish_byte_link::<C>(
                    &self.state.atomic, Tracked(&mut point), Tracked(view),
                    Tracked(staged), Ghost(*successor), Ghost(vacant),
                );
                proof {
                    made = publication;
                    written = point;
                    freed = producer;
                    state = deposit(shared.constant(), owners, writer, point, publication, claim);
                }
            });
            (Ghost(made), Ghost(written), Tracked(freed))
        }}
    }
}

#[verus_verify]
impl<T: CompactPointer> LinkPublisher for PointerSlot<T> {
    #[allow(
        clippy::type_complexity,
        reason = "the ghost receipts erase from the plain build"
    )]
    #[inline(always)]
    unsafe fn publish_linked<C>(
        &self,
        _shared: Tracked<&Exchange<C, *mut u8>>,
        _writer: Tracked<&mut Progress<C, *mut u8>>,
        _claim: Tracked<LinkOffer>,
        _view: Tracked<&mut ViewSeen>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _vacant: Ghost<nat>,
    ) -> (
        Ghost<LinkPublication<C, *mut u8>>,
        Ghost<AtomicPointsTo<*mut u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked writer = _writer.get();
            let tracked claim = _claim.get();
            let tracked view = _view.get();
            let tracked staged = _staged.get();
            let tracked successor = _successor.get();
            let ghost vacant = _vacant@;
            let ghost made;
            let ghost written;
            let tracked freed;
        }
        // Strict provenance: the marker is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        proof_decl! { expose_compact_link_words(self, marker); }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let tracked (owners, mut point) = take_vacant(shared.constant(), state, writer);
                let (Tracked(publication), Tracked(producer)) = native::publish_pointer_link::<C>(
                    &self.ptr.atomic, marker, Tracked(&mut point), Tracked(view),
                    Tracked(staged), Ghost(*successor), Ghost(vacant),
                );
                proof {
                    made = publication;
                    written = point;
                    freed = producer;
                    state = deposit(shared.constant(), owners, writer, point, publication, claim);
                }
            });
            (Ghost(made), Ghost(written), Tracked(freed))
        }}
    }
}
