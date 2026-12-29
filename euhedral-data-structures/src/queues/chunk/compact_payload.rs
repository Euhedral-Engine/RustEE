// verus: proven
//! Exact pointer-word publication, access, and retirement for compact slots.

mod bounded_poll;
pub(super) mod bounded_release;
mod bounded_teardown;
mod claim_front;
#[cfg(verus_keep_ghost)]
pub(super) mod held_front;
mod native;
mod parking_receipt;

pub(in crate::queues) use super::boxed_storage::CompactBoundedState;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use held_front::HeldCompactFront;

use super::{CompactPointer, Ordering, PointerTag};
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use core::marker::PhantomData;
use core::ptr;
use euhedral_weak_memory::atomic_weak::PeekPublication;
use euhedral_weak_memory::thread_view::ViewAt;
pub(super) use native::CompactLease;
use vstd::prelude::*;

use crate::queues::queue_utils::LINK_ADDRESS;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{front_history, record_retirement};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_relaxed, store_insert_history,
    store_relaxed, store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;

#[cfg(verus_keep_ghost)]
pub(super) mod parked_front;
pub(in crate::queues) use parking_receipt::{ParkingMark, ParkingReceipt};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod physical;

verus! {

broadcast use group_view_history;

/// Single-word ring-buffer slot for [`CompactPointer`] types.
///
/// Packs slot state and value into one `AtomicPtr<u8>`:
/// - `null` = `EMPTY`
/// - `ptr::without_provenance_mut(1)` = `LINK`
/// - any non-null, 2-byte-aligned pointer = `FULL`
///
/// Publishing is a single release store, and eight slots fit in a 64-byte cache line on 64-bit
/// targets.
#[repr(transparent)]
pub struct PointerSlot<T: CompactPointer> {
    pub(super) ptr: PointerTag,
    pub(super) marker: PhantomData<T>,
}

#[allow(dead_code, reason = "publication custody erases from native Rust")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactPublication<T> {
    tracked lease: ViewAt<CompactLease<T>>,
    tracked write: PeekPublication,
}

#[allow(dead_code, reason = "the readable right erases from native Rust")]
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactRead<T> {
    tracked lease: CompactLease<T>,
    tracked write: PeekPublication,
}


impl<T: CompactPointer> CompactPublication<T> {
    pub(super) closed spec fn matches_parts(
        &self, lease: ViewAt<CompactLease<T>>, write: PeekPublication,
    ) -> bool {
        self.lease == lease && self.write == write
    }

    pub(super) proof fn into_parts(tracked self) -> (tracked parts: (ViewAt<CompactLease<T>>, PeekPublication))
        ensures self.matches_parts(parts.0, parts.1),
    {
        (self.lease, self.write)
    }

    pub(super) proof fn from_parts(
        original: Self, tracked parts: (ViewAt<CompactLease<T>>, PeekPublication),
    ) -> (tracked published: Self)
        requires original.matches_parts(parts.0, parts.1),
        ensures published == original,
    {
        let tracked (lease, write) = parts;
        CompactPublication { lease, write }
    }

    pub(super) closed spec fn matches(
        &self, slot: &PointerSlot<T>, point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        &&& slot.ptr.loc() == point.loc()
        &&& self.write.recorded_by(point)
        &&& self.write.value() == self.lease.value().pointer()
        &&& self.write.message_view().contains(self.lease.thread_view())
        &&& self.lease.thread_view().contains(self.lease.value().initialized_at())
        &&& self.write.value().addr() != 0
        &&& self.write.value().addr() != LINK_ADDRESS
    }

    pub(super) closed spec fn item(&self) -> T { self.lease.value().value() }
    pub(super) closed spec fn staged_view(&self) -> ThreadView { self.lease.thread_view() }
    pub(super) closed spec fn raw(&self) -> *mut u8 { self.write.value() }
    pub(super) closed spec fn receipt(&self) -> StoreData { self.write.receipt() }
    pub(super) open spec fn stamp(&self) -> nat { self.receipt().timestamp }
    pub(super) open spec fn required_view(&self) -> ThreadView { self.receipt().message_view }

    pub(super) proof fn recorded_message(
        tracked &self, slot: &PointerSlot<T>, point: AtomicPointsTo<*mut u8>,
    )
        requires self.matches(slot, point),
        ensures point.hist().get(self.stamp()) == Some((self.raw(), self.required_view())),
    {
        self.write.recorded_message(point);
    }

    pub(super) proof fn access(
        tracked self, slot: &PointerSlot<T>, point: AtomicPointsTo<*mut u8>, tracked seen: ViewSeen,
    ) -> (tracked readable: CompactRead<T>)
        requires self.matches(slot, point), seen@.contains(self.required_view()),
        ensures readable.matches(slot, point), readable.item() == self.item(),
            readable.raw() == self.raw(), readable.stamp() == self.stamp(),
            readable.required_view() == self.required_view(),
    {
        let ghost staged = self.lease.thread_view();
        let tracked lease = self.lease.into_inner(seen);
        ThreadView::contains_trans(self.write.message_view(), staged, lease.initialized_at());
        CompactRead { lease, write: self.write }
    }
}

impl<T: CompactPointer> CompactRead<T> {
    pub(super) closed spec fn matches(
        &self, slot: &PointerSlot<T>, point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        &&& slot.ptr.loc() == point.loc()
        &&& self.write.recorded_by(point)
        &&& self.write.value() == self.lease.pointer()
        &&& self.write.message_view().contains(self.lease.initialized_at())
        &&& self.write.value().addr() != 0
        &&& self.write.value().addr() != LINK_ADDRESS
    }

    pub(super) closed spec fn item(&self) -> T { self.lease.value() }
    pub(super) closed spec fn raw(&self) -> *mut u8 { self.write.value() }
    pub(super) closed spec fn stamp(&self) -> nat { self.write.timestamp() }
    pub(super) closed spec fn required_view(&self) -> ThreadView { self.write.message_view() }

    pub(super) proof fn into_lease_matched(
        tracked self, slot: &PointerSlot<T>, point: AtomicPointsTo<*mut u8>,
    ) -> (tracked out: (CompactLease<T>, PeekPublication))
        requires self.matches(slot, point),
        ensures
            compact_lease_value(out.0) == self.item(),
            compact_lease_pointer(out.0) == self.raw(),
            out.1.recorded_by(point),
            out.1.value() == self.raw(),
            out.1.timestamp() == self.stamp(),
            out.1.message_view() == self.required_view(),
            compact_lease_visible(out.0, out.1.message_view()),
    {
        (self.lease, self.write)
    }
}

} // verus!

#[verus_verify]
impl<T: CompactPointer> PointerSlot<T> {
    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<AtomicPointsTo<*mut u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.ptr.loc() == init.0@.loc(),
            init.0@.hist().is_singleton(init.2@, (ptr::null_mut(), init.1@@)),
            sees_latest(init.0@, init.1@@, init.2@),
    )]
    pub(super) fn initialize_payload() -> Self {
        proof_decl! { let tracked point; let tracked view; let ghost stamp; }
        let ptr = {
            proof_with! { => (Tracked(point), Tracked(view), Ghost(stamp)) }
            PointerTag::new(ptr::null_mut())
        };
        proof_with! { |= (Tracked(point), Tracked(view), Ghost(stamp)) }
        Self {
            ptr,
            marker: PhantomData,
        }
    }

    #[inline(always)]
    #[verus_spec(raw =>
        with Tracked(view): Tracked<&mut ViewSeen> -> staged: Tracked<ViewAt<CompactLease<T>>>
        ensures
            staged_release(staged@, raw, value),
            final(view)@ == staged@.thread_view(),
            final(view)@.contains(old(view)@),
            raw.addr() != 0, raw.addr() != LINK_ADDRESS, raw.addr() & 1usize == 0,
        opens_invariants any
        no_unwind
    )]
    pub(super) fn stage_payload(value: T) -> *mut u8 {
        let (raw, _lease, _seen) = native::encode(value);
        debug_assert!(
            raw.addr() != 0 && raw.addr() != LINK_ADDRESS && (raw.addr() & 1) == 0,
            "CompactPointer::into_raw must return a non-null, 2-byte-aligned pointer"
        );
        proof_decl! {
            let ghost raw_address = raw.addr();
            assert(raw_address != LINK_ADDRESS) by (bit_vector)
                requires raw_address & 1usize == 0, LINK_ADDRESS == 1;
            let tracked (owner, ready) = ViewAt::new_incl(_lease.get(), view.join(_seen.get()));
            *view = ready;
        }
        proof_with! { |= Tracked(owner) }
        raw
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the compact publication"
    )]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(empty): Ghost<nat> -> published: Tracked<CompactPublication<T>>
        requires self.ptr.loc() == old(point).loc(), sees_latest(*old(point), old(view)@, empty),
            old(point).hist().value(empty).addr() == 0,
        ensures self.ptr.loc() == final(point).loc(),
            published@.matches(self, *final(point)), published@.item() == value,
            published@.staged_view().contains(old(view)@),
            store_release(*old(point), *final(point),
                published@.staged_view(), final(view)@, published@.raw(), published@.stamp(), published@.required_view()),
            published@.receipt().order == Ordering::Release,
            published@.receipt().timestamp == published@.stamp(),
            published@.receipt().message_view == published@.required_view(),
            published@.raw().addr() != 0, published@.raw().addr() != LINK_ADDRESS,
            store_insert_history(*old(point), *final(point), published@.raw(),
                published@.stamp(), published@.required_view()),
            sees_latest(*final(point), final(view)@, published@.stamp()),
            final(point).writer_view(published@.stamp()) == final(view)@,
            final(view)@ == published@.required_view(),
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub(super) fn publish_payload(&self, value: T) {
        proof_decl! {
            let ghost before = *point;
            let ghost start = view@;
            let tracked owner;
            let tracked write;
        }
        let raw = {
            proof_with! { Tracked(view) => Tracked(owner) }
            Self::stage_payload(value)
        };
        {
            proof_with! { Tracked(point), Tracked(view) => Tracked(write) }
            self.ptr.publish_value(raw);
        }
        proof! {
            before.get_timestamp_monotonic(owner.thread_view(), start);
            let ghost recorded = StoreData { timestamp: write.timestamp(), message_view: write.message_view(),
                order: Ordering::Release };
            published_latest(before, *point, owner.thread_view(), view@, raw, empty, recorded);
            let raw_address = raw.addr();
            assert(raw_address != LINK_ADDRESS) by (bit_vector)
                requires raw_address & 1usize == 0, LINK_ADDRESS == 1;
            assert(write.recorded_by(*point));
            write.recorded_message(*point);
            assert(write.value() == owner.value().pointer());
            assert(write.message_view().contains(owner.thread_view()));
        }
        proof_decl! { let tracked published = CompactPublication { lease: owner, write }; }
        proof_with! { |= Tracked(published) }
        ()
    }

    /// # Safety
    ///
    /// The consumer must acquire this publication and inherit earlier clears
    /// through the consumer handoff. It must hold the word and the readable
    /// lease until the reference expires, before allowing the next write.
    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the readable lease and view to the shared borrow"
    )]
    #[verus_spec(value =>
        with Tracked(readable): Tracked<&'a CompactRead<T>>,
            Tracked(point): Tracked<&'a AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&'a ViewSeen>
        requires readable.matches(self, *point),
            sees_latest(*point, view@, readable.stamp()),
            point.covers_writes(readable.stamp(), view@),
            view@.contains(readable.required_view()),
        ensures *value == readable.item(),
        opens_invariants none
        no_unwind
    )]
    pub(super) unsafe fn peek_payload<'a>(&'a self) -> &'a T {
        proof! { readable.write.recorded_message(*point); }
        // SAFETY: The caller supplies the ordered consumer handoff and
        // publication. The word stays on loan for the returned borrow.
        let word = unsafe {
            proof_with! { Tracked(point), Tracked(view), Tracked(&readable.write) }
            self.ptr.borrow_word_for_peek()
        };
        // SAFETY: The current pointer word and readable lease describe the same shared value.
        verus_exec_expr! { unsafe { native::borrow(word, Tracked(&readable.lease), Tracked(view)) } }
    }

    /// # Safety
    ///
    /// The caller cleared the slot word and owns the matching readable lease.
    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(readable): Tracked<CompactRead<T>>, Tracked(view): Tracked<&ViewSeen>,
            Ghost(point): Ghost<AtomicPointsTo<*mut u8>>
        requires
            readable.matches(self, point),
            raw == readable.raw(),
            view@.contains(readable.required_view()),
        ensures value == readable.item(),
        opens_invariants any
        no_unwind
    )]
    pub(super) unsafe fn recover_read(&self, raw: *mut u8) -> T {
        proof! {
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                view@, readable.required_view(), readable.lease.initialized_at(),
            );
        }
        // SAFETY: The matching lease carries the original pointer and exclusive ownership.
        verus_exec_expr! { unsafe { native::recover(raw, Tracked(readable.lease), Tracked(view)) } }
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(lease): Tracked<CompactLease<T>>, Tracked(view): Tracked<&ViewSeen>
        requires raw == lease_pointer(lease), view@.contains(lease_initialized_at(lease)),
        ensures value == lease.value(),
        opens_invariants any
        no_unwind
    )]
    pub(super) unsafe fn recover_payload(raw: *mut u8) -> T {
        // SAFETY: The caller holds the exclusive compact lease matching `raw`.
        verus_exec_expr! { unsafe { native::recover(raw, Tracked(lease), Tracked(view)) } }
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(readable): Tracked<CompactRead<T>>, Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>,
            Tracked(view): Tracked<&mut ViewSeen> -> retired: (Ghost<StoreData>, Ghost<LoadData>, Ghost<ThreadView>)
        requires readable.matches(self, *old(point)),
            sees_latest(*old(point), old(view)@, readable.stamp()),
            old(view)@.contains(readable.required_view()),
        ensures value == readable.item(), retired.0@.order == Ordering::Relaxed,
            self.ptr.loc() == final(point).loc(),
            sees_latest(*final(point), final(view)@, retired.0@.timestamp),
            readable.stamp() < retired.0@.timestamp,
            final(point).hist().value(retired.0@.timestamp).addr() == 0,
            front_history(*final(point), retired.0@.timestamp, ptr::null_mut(), None),
            store_insert_history(*old(point), *final(point), ptr::null_mut(),
                retired.0@.timestamp, retired.0@.message_view),
            retired.1@.order == Ordering::Relaxed, retired.1@.timestamp == readable.stamp(),
            retired.2@.contains(old(view)@), final(view)@.contains(retired.2@),
            load_relaxed(*old(point), old(view)@, retired.2@, readable.raw(),
                retired.1@.timestamp, retired.1@.message_view),
            store_relaxed(*old(point), *final(point), retired.2@, final(view)@, ptr::null_mut(),
                retired.0@.timestamp, retired.0@.message_view),
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub(super) fn take_payload(&self) -> T {
        proof_decl! { let ghost before = *point; let ghost start = view@; let ghost read; }
        let raw = {
            proof_with! { Tracked(&*point), Tracked(view) => Ghost(read) }
            self.ptr.load(Ordering::Relaxed)
        };
        proof_decl! { let ghost loaded = view@; let ghost cleared; }
        {
            proof_with! { Tracked(point), Tracked(view) => Ghost(cleared) }
            self.ptr.store(ptr::null_mut(), Ordering::Relaxed);
        }
        proof! {
            readable.write.recorded_message(before);
            assert(read.timestamp == readable.stamp());
            assert(raw == readable.raw());
            before.get_timestamp_monotonic(loaded, start);
            published_latest(before, *point, loaded, view@, ptr::null_mut(), readable.stamp(), cleared);
            record_retirement(before, *point, readable.stamp(), ptr::null_mut(), cleared);
        }
        // SAFETY: The latest load returned the exact original pointer and its lease is consumed.
        let value = verus_exec_expr! { unsafe { native::recover(raw, Tracked(readable.lease), Tracked(&*view)) } };
        proof_with! { |= (Ghost(cleared), Ghost(read), Ghost(loaded)) }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<AtomicPointsTo<*mut u8>>, Tracked(readable): Tracked<Option<CompactRead<T>>>,
            Tracked(view): Tracked<ViewSeen>, Ghost(tip): Ghost<nat>
            -> dropped: Tracked<Option<Dropped<T>>>
        requires old(self).ptr.loc() == point.loc(), point.hist().is_max_timestamp(tip),
            readable.is_some() == (point.hist().value(tip).addr() != 0
                && point.hist().value(tip).addr() != LINK_ADDRESS),
            readable matches Some(full) ==> full.matches(old(self), point)
                && full.stamp() == tip && view@.contains(full.required_view()),
        ensures
            dropped@.is_some() == readable.is_some(),
            readable matches Some(full) ==> dropped@ matches Some(item) && item.value() == full.item(),
        opens_invariants any
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    pub(super) fn drop_payload_if_full(&mut self) {
        proof_decl! { let ghost snapshot = point; let tracked mut dropped = None; }
        let word = {
            proof_with! { Tracked(point), Ghost(tip) }
            self.ptr.word_for_drop()
        };
        let raw = *word;
        if raw.addr() != 0 && raw.addr() != LINK_ADDRESS {
            *word = ptr::null_mut();
            proof_decl! { let tracked full = readable.tracked_unwrap(); }
            proof! { full.write.recorded_message(snapshot); }
            // SAFETY: The exclusive latest FULL word supplies the matching still-owned lease.
            let _discarded = verus_exec_expr! { unsafe { native::discard::<T>(raw, Tracked(full.lease), Tracked(&view)) } };
            proof_decl! { dropped = Some(_discarded.get()); }
        }
        proof_with! { |= Tracked(dropped) }
        ()
    }
}

verus! {
pub(super) closed spec fn lease_pointer<T>(lease: CompactLease<T>) -> *mut u8 {
    lease.pointer()
}

pub(super) closed spec fn lease_initialized_at<T>(lease: CompactLease<T>) -> ThreadView {
    lease.initialized_at()
}

pub(super) closed spec fn staged_release<T: CompactPointer>(
    owner: ViewAt<CompactLease<T>>, raw: *mut u8, value: T,
) -> bool {
    &&& owner.value().pointer() == raw && owner.value().value() == value
    &&& owner.thread_view().contains(owner.value().initialized_at())
}

pub(super) proof fn expose_staged_release<T: CompactPointer>(
    owner: ViewAt<CompactLease<T>>, raw: *mut u8, value: T,
)
    requires staged_release(owner, raw, value),
    ensures
        lease_pointer(owner.value()) == raw,
        owner.value().value() == value,
        owner.thread_view().contains(lease_initialized_at(owner.value())),
{}

pub(super) closed spec fn compact_lease_pointer<T: CompactPointer>(lease: CompactLease<T>) -> *mut u8 {
    lease.pointer()
}

pub(super) closed spec fn compact_lease_value<T: CompactPointer>(lease: CompactLease<T>) -> T {
    lease.value()
}

pub(super) closed spec fn compact_lease_visible<T: CompactPointer>(
    lease: CompactLease<T>, view: ThreadView,
) -> bool {
    view.contains(lease.initialized_at())
}

pub(super) proof fn compact_lease_visible_later<T: CompactPointer>(
    lease: CompactLease<T>, earlier: ThreadView, later: ThreadView,
)
    requires compact_lease_visible(lease, earlier), later.contains(earlier),
    ensures compact_lease_visible(lease, later),
{
    ThreadView::contains_trans(later, earlier, lease.initialized_at());
}

pub(super) unsafe fn recover_compact_lease<T: CompactPointer>(
    raw: *mut u8,
    Tracked(lease): Tracked<CompactLease<T>>,
    Tracked(view): Tracked<&ViewSeen>,
) -> (value: T)
    requires raw == compact_lease_pointer(lease), compact_lease_visible(lease, view@),
    ensures value == compact_lease_value(lease),
    opens_invariants any
    no_unwind
{
    unsafe { native::recover(raw, Tracked(lease), Tracked(view)) }
}

pub(super) proof fn pack_release<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, i: usize, point: AtomicPointsTo<*mut u8>,
    tracked owner: ViewAt<CompactLease<T>>, tracked write: PeekPublication, raw: *mut u8, value: T,
) -> (tracked parts: physical::PublicationParts<T>)
    requires
        i < slots.len(), point.loc() == slots[i as int].ptr.loc(), write.recorded_by(point),
        write.value() == raw, staged_release(owner, raw, value),
        raw.addr() != 0, raw.addr() != LINK_ADDRESS,
        write.message_view().contains(owner.thread_view()),
    ensures
        physical::packed_item(parts) == value,
        write.receipt().order == Ordering::Release,
        physical::records(slots, i, parts, point, crate::queues::verus::front_history::FrontMessage {
            stamp: write.receipt().timestamp, word: raw, message: write.receipt().message_view,
        }),
{
    write.recorded_message(point);
    let tracked item = CompactPublication { lease: owner, write };
    item.pack_recorded(slots, i, point)
}
}
